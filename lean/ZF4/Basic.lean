/-!
# Basic Definitions for Simple Graphs, Zero Forcing, and Unimodality

Self-contained formalization in pure Lean 4 (no external dependencies).
-/

namespace ZF4

/-- A finite simple graph on `Fin n` with decidable boolean adjacency. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

namespace SimpleGraph

/-- The complement graph `G = H̄`. -/
def compl {n : Nat} (H : SimpleGraph n) : SimpleGraph n where
  adj u v := (u != v) && !H.adj u v
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u != v) = true := bne_iff_ne.mpr h
      have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
      simp [h1, h2, H.symm u v]
  loopless u := by simp

theorem compl_adj_true_iff {n : Nat} (H : SimpleGraph n) {u v : Fin n} :
    H.compl.adj u v = true ↔ u ≠ v ∧ H.adj u v = false := by
  simp [compl, bne_iff_ne]

theorem compl_adj_false_iff {n : Nat} (H : SimpleGraph n) {u v : Fin n} :
    H.compl.adj u v = false ↔ u = v ∨ H.adj u v = true := by
  cases h : H.adj u v <;> by_cases heq : u = v <;> simp [compl, h, heq]

/-- Degree of vertex `u` in `G`. -/
def deg {n : Nat} (G : SimpleGraph n) (u : Fin n) : Nat :=
  (List.finRange n).countP (fun v => G.adj u v)

/-- Maximum degree of `G`. -/
def maxDeg {n : Nat} (G : SimpleGraph n) : Nat :=
  (List.finRange n).foldl (fun acc u => max acc (G.deg u)) 0

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat), init ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], init => Nat.le_refl init
  | x :: xs, init =>
    Nat.le_trans (Nat.le_max_left init (f x)) (foldl_max_ge_init f xs (max init (f x)))

private theorem foldl_max_ge_mem {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat) {a : α}, a ∈ l →
      f a ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], _, _, h => nomatch h
  | x :: xs, init, a, h => by
    cases h with
    | head =>
      exact Nat.le_trans (Nat.le_max_right init (f x)) (foldl_max_ge_init f xs (max init (f x)))
    | tail _ hmem =>
      exact foldl_max_ge_mem f xs (max init (f x)) hmem

theorem deg_le_maxDeg {n : Nat} (G : SimpleGraph n) (u : Fin n) :
    G.deg u ≤ G.maxDeg :=
  foldl_max_ge_mem G.deg (List.finRange n) 0 (List.mem_finRange u)

/-- Two vertices `x, y` are twins in `H` if every vertex outside `{x, y}` has the
same adjacency to `x` and `y`. -/
def IsTwin {n : Nat} (H : SimpleGraph n) (x y : Fin n) : Prop :=
  ∀ u : Fin n, u ≠ x → u ≠ y → H.adj u x = H.adj u y

end SimpleGraph

/-- A subset of `Fin n`, used to represent either initial white sets or initial blue sets. -/
abbrev VertexSet (n : Nat) := Fin n → Bool

/-- Cardinality of a vertex set. -/
def card {n : Nat} (S : VertexSet n) : Nat :=
  (List.finRange n).countP S

/-- The empty white set (all vertices blue). -/
def allBlue (n : Nat) : VertexSet n := fun _ => false

/-- Flip vertex `v` from white to blue (remove `v` from white set `W`). -/
def eraseVertex {n : Nat} (W : VertexSet n) (v : Fin n) : VertexSet n :=
  fun x => if x == v then false else W x

/-- Complement of a vertex set (switches blue and white sets). -/
def complSet {n : Nat} (S : VertexSet n) : VertexSet n :=
  fun x => !S x

/-- Standard zero forcing step on white sets:
a blue vertex `u` forces a white vertex `v` in `G` if `v` is the unique white neighbor of `u` in `G`. -/
def ForceStep {n : Nat} (G : SimpleGraph n) (W W' : VertexSet n) : Prop :=
  ∃ u v : Fin n,
    W u = false ∧
    W v = true ∧
    G.adj u v = true ∧
    (∀ w : Fin n, G.adj u w = true → W w = true → w = v) ∧
    W' = eraseVertex W v

/-- `CanForce G W` holds iff starting with white set `W` (and blue set `complSet W`),
repeated zero forcing steps can turn all vertices blue. -/
inductive CanForce {n : Nat} (G : SimpleGraph n) : VertexSet n → Prop
  | allBlue : CanForce G (allBlue n)
  | step {W W' : VertexSet n} : ForceStep G W W' → CanForce G W' → CanForce G W

/-- `IsZeroForcingSet G B` holds iff `B` is an initial blue zero forcing set of `G`. -/
def IsZeroForcingSet {n : Nat} (G : SimpleGraph n) (B : VertexSet n) : Prop :=
  CanForce G (complSet B)

/-- Downward closure of `CanForce`: turning additional white vertices blue preserves success. -/
theorem CanForce.subset {n : Nat} {G : SimpleGraph n} {W : VertexSet n}
    (h : CanForce G W) : ∀ {W' : VertexSet n}, (∀ x, W' x = true → W x = true) → CanForce G W' := by
  induction h with
  | allBlue =>
    intro W' hsub
    have heq : W' = ZF4.allBlue n := by
      funext x
      cases hx : W' x
      · rfl
      · exfalso
        have := hsub x hx
        simp [ZF4.allBlue] at this
    rw [heq]
    exact CanForce.allBlue
  | @step W W₁ hstep _ ih =>
    intro W' hsub
    rcases hstep with ⟨u, v, hu, hv, hadj, huniq, hW₁⟩
    by_cases hWv : W' v = true
    · refine CanForce.step ⟨u, v, ?_, hWv, hadj, ?_, rfl⟩ (ih ?_)
      · cases hu' : W' u
        · rfl
        · exfalso
          have := hsub u hu'
          rw [hu] at this
          contradiction
      · intro w hG hW'w
        exact huniq w hG (hsub w hW'w)
      · intro x hx
        rw [hW₁]
        simp only [eraseVertex] at hx ⊢
        by_cases hxv : x = v
        · simp [hxv] at hx
        · have hne : (x == v) = false := beq_false_of_ne hxv
          simp [hne] at hx ⊢
          exact hsub x hx
    · apply ih
      intro x hx
      rw [hW₁]
      simp only [eraseVertex]
      by_cases hxv : x = v
      · subst hxv
        exact absurd hx hWv
      · have hne : (x == v) = false := beq_false_of_ne hxv
        simp [hne]
        exact hsub x hx

/-- Confluence corollary: any legal forcing step preserves `CanForce`. -/
theorem CanForce.step_iff {n : Nat} {G : SimpleGraph n} {W W' : VertexSet n}
    (hstep : ForceStep G W W') : CanForce G W ↔ CanForce G W' := by
  constructor
  · intro hW
    rcases hstep with ⟨_, v, _, _, _, _, rfl⟩
    refine hW.subset ?_
    intro x hx
    simp only [eraseVertex] at hx
    by_cases hxv : x = v
    · simp [hxv] at hx
    · have hne : (x == v) = false := beq_false_of_ne hxv
      simp [hne] at hx
      exact hx
  · exact CanForce.step hstep

/-- Utility lemmas for `List.countP` and `card`. -/
theorem countP_le_of_imp {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ x, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [List.countP_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.le_trans (countP_le_of_imp xs h) (Nat.le_add_right _ _)
    · have hq : q x = true := h x hp
      simp [hq]
      exact countP_le_of_imp xs h

theorem countP_eraseVertex {n : Nat} (W : VertexSet n) (v : Fin n) (hv : W v = true) :
    card (eraseVertex W v) + 1 = card W := by
  unfold card
  have hmem : v ∈ List.finRange n := List.mem_finRange v
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  suffices ∀ (l : List (Fin n)), l.Nodup →
      (v ∈ l → l.countP (eraseVertex W v) + 1 = l.countP W) ∧
      (v ∉ l → l.countP (eraseVertex W v) = l.countP W) from
    (this (List.finRange n) hnodup).1 hmem
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨(fun h => nomatch h), (fun _ => rfl)⟩
  | cons a xs ih =>
    intro hnd
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hxs_nd⟩
    rcases ih hxs_nd with ⟨ih_in, ih_out⟩
    constructor
    · intro hvin
      simp only [List.countP_cons]
      by_cases hav : a = v
      · subst hav
        have heq := ih_out ha_not
        simp [eraseVertex, hv, heq]
      · have hv_xs : v ∈ xs := by
          cases hvin with
          | head => exact absurd rfl hav
          | tail _ h => exact h
        have hne : (a == v) = false := beq_false_of_ne hav
        have heq := ih_in hv_xs
        simp only [eraseVertex, hne, Bool.false_eq_true, ↓reduceIte]
        cases W a <;> simp <;> omega
    · intro hvnot
      have hav : a ≠ v := fun h => hvnot (h ▸ List.Mem.head xs)
      have hv_not_xs : v ∉ xs := fun h => hvnot (List.Mem.tail a h)
      have hne : (a == v) = false := beq_false_of_ne hav
      simp only [List.countP_cons, eraseVertex, hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih_out hv_not_xs]

theorem card_allBlue (n : Nat) : card (allBlue n) = 0 := by
  unfold card allBlue
  induction List.finRange n with
  | nil => rfl
  | cons _ xs ih => simp [ih]

theorem card_eq_zero_iff {n : Nat} (W : VertexSet n) : card W = 0 ↔ W = allBlue n := by
  constructor
  · intro h
    funext x
    cases hx : W x
    · rfl
    · exfalso
      have hmem : x ∈ List.finRange n := List.mem_finRange x
      have hpos : 0 < (List.finRange n).countP W := List.countP_pos_iff.mpr ⟨x, hmem, hx⟩
      unfold card at h
      omega
  · intro h
    rw [h]
    exact card_allBlue n

theorem card_complSet {n : Nat} (S : VertexSet n) : card (complSet S) + card S = n := by
  unfold card complSet
  have hlen : (List.finRange n).length = n := List.length_finRange
  suffices ∀ l : List (Fin n), l.countP (fun x => !S x) + l.countP S = l.length by
    simpa [hlen] using this (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.countP_cons, List.length_cons]
    cases S a <;> simp <;> omega

/-- General upper bound: if `H` has max degree `d`, no white set of size `> d + 1` can be forced in `H̄`. -/
theorem not_CanForce_of_card_gt {n : Nat} (H : SimpleGraph n) {W : VertexSet n}
    (hcard : H.maxDeg + 1 < card W) : ¬ CanForce H.compl W := by
  intro hcf
  cases hcf with
  | allBlue =>
    rw [card_allBlue] at hcard
    omega
  | step hstep _ =>
    rcases hstep with ⟨u, v, hu, hv, _, huniq, _⟩
    have hsub : ∀ x, eraseVertex W v x = true → H.adj u x = true := by
      intro x hx
      simp only [eraseVertex] at hx
      by_cases hxv : x = v
      · simp [hxv] at hx
      · have hne : (x == v) = false := beq_false_of_ne hxv
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hx
        cases hadj : H.compl.adj u x
        · have hdisj := (H.compl_adj_false_iff).mp hadj
          cases hdisj with
          | inl hux =>
            subst hux
            rw [hu] at hx
            contradiction
          | inr h => exact h
        · exact absurd (huniq x hadj hx) hxv
    have hle1 : card (eraseVertex W v) ≤ H.deg u :=
      countP_le_of_imp (List.finRange n) hsub
    have hle2 : H.deg u ≤ H.maxDeg := H.deg_le_maxDeg u
    have hsz : card (eraseVertex W v) + 1 = card W := countP_eraseVertex W v hv
    omega

/-- Singleton vertex set `{v}`. -/
def singletonSet {n : Nat} (v : Fin n) : VertexSet n :=
  fun x => x == v

/-- Two-element vertex set `{x, y}`. -/
def pairSet {n : Nat} (x y : Fin n) : VertexSet n :=
  fun z => (z == x) || (z == y)

theorem card_singletonSet {n : Nat} (v : Fin n) : card (singletonSet v) = 1 := by
  have h1 : eraseVertex (singletonSet v) v = allBlue n := by
    funext x
    by_cases h : x = v
    · simp [eraseVertex, allBlue, h]
    · have hne : (x == v) = false := beq_false_of_ne h
      simp [eraseVertex, singletonSet, allBlue, hne]
  have h2 := countP_eraseVertex (singletonSet v) v (by simp [singletonSet])
  rw [h1, card_allBlue] at h2
  omega

theorem card_pairSet {n : Nat} {x y : Fin n} (hne : x ≠ y) : card (pairSet x y) = 2 := by
  have h1 : eraseVertex (pairSet x y) x = singletonSet y := by
    funext z
    by_cases hzx : z = x
    · subst hzx
      have hxy : (z == y) = false := beq_false_of_ne hne
      simp [eraseVertex, singletonSet, hxy]
    · have hzx' : (z == x) = false := beq_false_of_ne hzx
      simp [eraseVertex, pairSet, singletonSet, hzx']
  have h2 := countP_eraseVertex (pairSet x y) x (by simp [pairSet])
  rw [h1, card_singletonSet] at h2
  omega

theorem CanForce_singleton_of_neighbor {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (hadj : G.adj u v = true) : CanForce G (singletonSet v) := by
  have huv : u ≠ v := by
    intro heq; subst heq; rw [G.loopless] at hadj; contradiction
  have hstep : ForceStep G (singletonSet v) (allBlue n) := by
    refine ⟨u, v, ?_, by simp [singletonSet], hadj, ?_, ?_⟩
    · simp [singletonSet, beq_false_of_ne huv]
    · intro w _ hw
      simpa [singletonSet] using hw
    · funext x
      by_cases h : x = v
      · simp [eraseVertex, allBlue, h]
      · simp [eraseVertex, singletonSet, allBlue, beq_false_of_ne h]
  exact CanForce.step hstep CanForce.allBlue

theorem CanForce_pair_iff_not_twin {n : Nat} (H : SimpleGraph n)
    (hmin : ∀ z : Fin n, ∃ u : Fin n, H.compl.adj u z = true)
    {x y : Fin n} (hxy : x ≠ y) :
    CanForce H.compl (pairSet x y) ↔ ¬ H.IsTwin x y := by
  constructor
  · intro hcf htwin
    generalize hW : pairSet x y = W at hcf
    cases hcf with
    | allBlue =>
      have : pairSet x y x = allBlue n x := congrFun hW x
      simp [pairSet, allBlue] at this
    | step hstep _ =>
      rw [← hW] at hstep
      rcases hstep with ⟨u, v, hu, hv, hadj, huniq, _⟩
      have hux : u ≠ x := by
        intro heq; subst heq; simp [pairSet] at hu
      have huy : u ≠ y := by
        intro heq; subst heq; simp [pairSet] at hu
      have hsame : H.adj u x = H.adj u y := htwin u hux huy
      have hvxy : v = x ∨ v = y := by
        simp [pairSet] at hv; exact hv
      rcases hvxy with hvx | hvy
      · rw [hvx] at hadj
        have hHx : H.adj u x = false := (H.compl_adj_true_iff.mp hadj).2
        have hHy : H.adj u y = false := hsame ▸ hHx
        have hGy : H.compl.adj u y = true := H.compl_adj_true_iff.mpr ⟨huy, hHy⟩
        have : y = x := hvx ▸ huniq y hGy (by simp [pairSet])
        exact hxy this.symm
      · rw [hvy] at hadj
        have hHy : H.adj u y = false := (H.compl_adj_true_iff.mp hadj).2
        have hHx : H.adj u x = false := hsame.symm ▸ hHy
        have hGx : H.compl.adj u x = true := H.compl_adj_true_iff.mpr ⟨hux, hHx⟩
        have : x = y := hvy ▸ huniq x hGx (by simp [pairSet])
        exact hxy this
  · intro hnt
    have hex : ∃ u : Fin n, u ≠ x ∧ u ≠ y ∧ H.adj u x ≠ H.adj u y := by
      apply Classical.byContradiction
      intro hall
      apply hnt
      intro u hux huy
      apply Classical.byContradiction
      intro hne
      exact hall ⟨u, hux, huy, hne⟩
    rcases hex with ⟨u, hux, huy, hdiff⟩
    cases hx : H.adj u x <;> cases hy : H.adj u y
    · exact absurd (hx.trans hy.symm) hdiff
    · -- u is adjacent to x in G, non-adjacent to y in G -> u forces x
      rcases hmin y with ⟨w, hw⟩
      have hstep : ForceStep H.compl (pairSet x y) (singletonSet y) := by
        refine ⟨u, x, ?_, by simp [pairSet], H.compl_adj_true_iff.mpr ⟨hux, hx⟩, ?_, ?_⟩
        · simp [pairSet, beq_false_of_ne hux, beq_false_of_ne huy]
        · intro z hGz hWz
          have hzx : z = x ∨ z = y := by simpa [pairSet] using hWz
          rcases hzx with rfl | rfl
          · rfl
          · exfalso
            have := (H.compl_adj_true_iff.mp hGz).2
            rw [hy] at this
            contradiction
        · funext z
          by_cases hzx : z = x
          · subst hzx; simp [eraseVertex, singletonSet, beq_false_of_ne hxy]
          · simp [eraseVertex, pairSet, singletonSet, beq_false_of_ne hzx]
      exact CanForce.step hstep (CanForce_singleton_of_neighbor hw)
    · -- u is adjacent to y in G, non-adjacent to x in G -> u forces y
      rcases hmin x with ⟨w, hw⟩
      have hstep : ForceStep H.compl (pairSet x y) (singletonSet x) := by
        refine ⟨u, y, ?_, by simp [pairSet], H.compl_adj_true_iff.mpr ⟨huy, hy⟩, ?_, ?_⟩
        · simp [pairSet, beq_false_of_ne hux, beq_false_of_ne huy]
        · intro z hGz hWz
          have hzx : z = x ∨ z = y := by simpa [pairSet] using hWz
          rcases hzx with rfl | rfl
          · exfalso
            have := (H.compl_adj_true_iff.mp hGz).2
            rw [hx] at this
            contradiction
          · rfl
        · funext z
          by_cases hzy : z = y
          · subst hzy; simp [eraseVertex, singletonSet, beq_false_of_ne (Ne.symm hxy)]
          · simp [eraseVertex, pairSet, singletonSet, beq_false_of_ne hzy]
      exact CanForce.step hstep (CanForce_singleton_of_neighbor hw)
    · exact absurd (hx.trans hy.symm) hdiff

/-- Exact cardinality of a predicate via bijection with `Fin k`. -/
def HasCard {α : Type} (P : α → Prop) (k : Nat) : Prop :=
  ∃ f : Fin k → α, Function.Injective f ∧ ∀ x, P x ↔ ∃ i, f i = x

/-- Pigeonhole principle: no injective map from `Fin (m + 1)` to `Fin m`. -/
private theorem no_inj_succ : ∀ {m : Nat} (f : Fin (m + 1) → Fin m), ¬ Function.Injective f
  | 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, f, hinj => by
    let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self _⟩
    let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self _⟩
    let g : Fin (m + 1) → Fin m := fun i =>
      let j : Fin (m + 2) := ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
      if h : f j = top then
        ⟨(f last).val, by
          have hne : f last ≠ top := fun hEq => by
            have := hinj (hEq.trans h.symm)
            have : m + 1 = i.val := congrArg Fin.val this
            omega
          have hlt := (f last).isLt
          have hval : (f last).val ≠ m := fun hv => hne (Fin.ext hv)
          omega⟩
      else
        ⟨(f j).val, by
          have hlt := (f j).isLt
          have hval : (f j).val ≠ m := fun hv => h (Fin.ext hv)
          omega⟩
    apply no_inj_succ g
    intro i₁ i₂ heq
    let j₁ : Fin (m + 2) := ⟨i₁.val, Nat.lt_trans i₁.isLt (Nat.lt_succ_self _)⟩
    let j₂ : Fin (m + 2) := ⟨i₂.val, Nat.lt_trans i₂.isLt (Nat.lt_succ_self _)⟩
    by_cases h1 : f j₁ = top <;> by_cases h2 : f j₂ = top
    · have := hinj (h1.trans h2.symm)
      have hval : j₁.val = j₂.val := congrArg Fin.val this
      exact Fin.ext hval
    · exfalso
      have hval : (f last).val = (f j₂).val := by
        simpa [g, j₁, j₂, h1, h2] using congrArg Fin.val heq
      have := hinj (Fin.ext hval)
      have : m + 1 = i₂.val := congrArg Fin.val this
      omega
    · exfalso
      have hval : (f j₁).val = (f last).val := by
        simpa [g, j₁, j₂, h1, h2] using congrArg Fin.val heq
      have := hinj (Fin.ext hval)
      have : i₁.val = m + 1 := congrArg Fin.val this
      omega
    · have hval : (f j₁).val = (f j₂).val := by
        simpa [g, j₁, j₂, h1, h2] using congrArg Fin.val heq
      have := hinj (Fin.ext hval)
      have hval' : j₁.val = j₂.val := congrArg Fin.val this
      exact Fin.ext hval'

private theorem le_of_inj_fin {a b : Nat} (f : Fin a → Fin b) (hinj : Function.Injective f) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · exfalso
    have hlt : b + 1 ≤ a := by omega
    let f' : Fin (b + 1) → Fin b := fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlt⟩
    apply no_inj_succ f'
    intro i₁ i₂ heq
    have := hinj heq
    exact Fin.ext (by simpa using congrArg Fin.val this)

theorem HasCard.unique {α : Type} {P : α → Prop} {k₁ k₂ : Nat}
    (h₁ : HasCard P k₁) (h₂ : HasCard P k₂) : k₁ = k₂ := by
  rcases h₁ with ⟨f₁, hinj₁, hmem₁⟩
  rcases h₂ with ⟨f₂, hinj₂, hmem₂⟩
  have h12 : k₁ ≤ k₂ := by
    have hmap : ∀ i : Fin k₁, ∃ j : Fin k₂, f₂ j = f₁ i := fun i =>
      (hmem₂ (f₁ i)).mp ((hmem₁ (f₁ i)).mpr ⟨i, rfl⟩)
    let g : Fin k₁ → Fin k₂ := fun i => Classical.choose (hmap i)
    apply le_of_inj_fin g
    intro a b hab
    have ha : f₂ (g a) = f₁ a := Classical.choose_spec (hmap a)
    have hb : f₂ (g b) = f₁ b := Classical.choose_spec (hmap b)
    apply hinj₁
    rw [← ha, ← hb, hab]
  have h21 : k₂ ≤ k₁ := by
    have hmap : ∀ i : Fin k₂, ∃ j : Fin k₁, f₁ j = f₂ i := fun i =>
      (hmem₁ (f₂ i)).mp ((hmem₂ (f₂ i)).mpr ⟨i, rfl⟩)
    let g : Fin k₂ → Fin k₁ := fun i => Classical.choose (hmap i)
    apply le_of_inj_fin g
    intro a b hab
    have ha : f₁ (g a) = f₂ a := Classical.choose_spec (hmap a)
    have hb : f₁ (g b) = f₂ b := Classical.choose_spec (hmap b)
    apply hinj₂
    rw [← ha, ← hb, hab]
  omega

theorem HasCard.iff {α : Type} {P Q : α → Prop} {k : Nat}
    (hiff : ∀ x, P x ↔ Q x) (h : HasCard P k) : HasCard Q k := by
  rcases h with ⟨f, hinj, hmem⟩
  exact ⟨f, hinj, fun x => (hiff x).symm.trans (hmem x)⟩

theorem HasCard.empty {α : Type} {P : α → Prop} (he : ∀ x, ¬ P x) : HasCard P 0 :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
   fun x => ⟨fun hx => absurd hx (he x), fun ⟨i, _⟩ => Fin.elim0 i⟩⟩

theorem HasCard.singleton {α : Type} {P : α → Prop} (a : α) (h : ∀ x, P x ↔ x = a) :
    HasCard P 1 :=
  ⟨fun _ => a, fun i j _ => by omega,
   fun x => ⟨fun hx => ⟨⟨0, Nat.zero_lt_one⟩, ((h x).mp hx).symm⟩,
             fun ⟨_, hi⟩ => (h x).mpr hi.symm⟩⟩

theorem HasCard.disjointUnion {α : Type} {P Q R : α → Prop} {a b : Nat}
    (hcover : ∀ x, P x ↔ Q x ∨ R x)
    (hdisj : ∀ x, ¬ (Q x ∧ R x))
    (hQ : HasCard Q a) (hR : HasCard R b) : HasCard P (a + b) := by
  rcases hQ with ⟨fQ, hinjQ, hmemQ⟩
  rcases hR with ⟨fR, hinjR, hmemR⟩
  let f : Fin (a + b) → α := fun i =>
    if h : i.val < a then fQ ⟨i.val, h⟩ else fR ⟨i.val - a, by omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j heq
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · simp only [f, hi, hj, ↓reduceDIte] at heq
      have := hinjQ heq
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · exfalso
      simp only [f, hi, hj, ↓reduceDIte] at heq
      have hq : Q (fQ ⟨i.val, hi⟩) := (hmemQ _).mpr ⟨_, rfl⟩
      have hr : R (fQ ⟨i.val, hi⟩) := heq ▸ (hmemR _).mpr ⟨_, rfl⟩
      exact hdisj _ ⟨hq, hr⟩
    · exfalso
      simp only [f, hi, hj, ↓reduceDIte] at heq
      have hr : R (fR ⟨i.val - a, by omega⟩) := (hmemR _).mpr ⟨_, rfl⟩
      have hq : Q (fR ⟨i.val - a, by omega⟩) := heq ▸ (hmemQ _).mpr ⟨_, rfl⟩
      exact hdisj _ ⟨hq, hr⟩
    · simp only [f, hi, hj, ↓reduceDIte] at heq
      have := hinjR heq
      have hval : i.val - a = j.val - a := congrArg Fin.val this
      exact Fin.ext (by omega)
  · intro x
    rw [hcover x, hmemQ x, hmemR x]
    constructor
    · intro h
      cases h with
      | inl hq =>
        rcases hq with ⟨i, hi⟩
        exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩, by simp [f, i.isLt, hi]⟩
      | inr hr =>
        rcases hr with ⟨j, hj⟩
        refine ⟨⟨a + j.val, by omega⟩, ?_⟩
        have hnot : ¬ (a + j.val < a) := by omega
        simp [f, hnot, hj]
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < a
      · left; exact ⟨⟨i.val, hlt⟩, by simpa [f, hlt] using hi⟩
      · right; exact ⟨⟨i.val - a, by omega⟩, by simpa [f, hlt] using hi⟩

theorem HasCard.prod {α β : Type} {P : α → Prop} {Q : β → Prop} {a b : Nat}
    (hP : HasCard P a) (hQ : HasCard Q b) :
    HasCard (fun p : α × β => P p.1 ∧ Q p.2) (a * b) := by
  rcases hP with ⟨fP, hinjP, hmemP⟩
  rcases hQ with ⟨fQ, hinjQ, hmemQ⟩
  by_cases hb : b = 0
  · subst hb
    simp only [Nat.mul_zero]
    exact HasCard.empty (fun p ⟨_, hq⟩ => by
      rcases (hmemQ p.2).mp hq with ⟨j, _⟩
      exact Fin.elim0 j)
  · have hbpos : 0 < b := Nat.pos_of_ne_zero hb
    let f : Fin (a * b) → α × β := fun i =>
      (fP ⟨i.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm a b))⟩,
       fQ ⟨i.val % b, Nat.mod_lt _ hbpos⟩)
    refine ⟨f, ?_, ?_⟩
    · intro i j heq
      have h1 := hinjP (congrArg Prod.fst heq)
      have h2 := hinjQ (congrArg Prod.snd heq)
      have hd : i.val / b = j.val / b := congrArg Fin.val h1
      have hm : i.val % b = j.val % b := congrArg Fin.val h2
      apply Fin.ext
      rw [← Nat.div_add_mod i.val b, ← Nat.div_add_mod j.val b, hd, hm]
    · intro ⟨x, y⟩
      constructor
      · intro ⟨hx, hy⟩
        rcases (hmemP x).mp hx with ⟨i, hi⟩
        rcases (hmemQ y).mp hy with ⟨j, hj⟩
        have hlt : i.val * b + j.val < a * b := by
          have hi' : i.val + 1 ≤ a := i.isLt
          have hmul : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi'
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        refine ⟨⟨i.val * b + j.val, hlt⟩, ?_⟩
        have hdiv : (i.val * b + j.val) / b = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hbpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hmod : (i.val * b + j.val) % b = j.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        simp [f, hdiv, hmod, hi, hj]
      · rintro ⟨i, hi⟩
        have h1 : fP _ = x := congrArg Prod.fst hi
        have h2 : fQ _ = y := congrArg Prod.snd hi
        exact ⟨(hmemP x).mpr ⟨_, h1⟩, (hmemQ y).mpr ⟨_, h2⟩⟩

theorem HasCard.ofBijection {α β : Type} {P : α → Prop} {Q : β → Prop} {k : Nat}
    (toFun : α → β) (invFun : β → α)
    (leftInv : ∀ x, P x → invFun (toFun x) = x)
    (rightInv : ∀ y, Q y → toFun (invFun y) = y)
    (mapP : ∀ x, P x → Q (toFun x))
    (mapQ : ∀ y, Q y → P (invFun y))
    (hQ : HasCard Q k) : HasCard P k := by
  rcases hQ with ⟨f, hinj, hmem⟩
  refine ⟨fun i => invFun (f i), ?_, ?_⟩
  · intro i j heq
    dsimp only at heq
    have hfi : Q (f i) := (hmem (f i)).mpr ⟨i, rfl⟩
    have hfj : Q (f j) := (hmem (f j)).mpr ⟨j, rfl⟩
    apply hinj
    rw [← rightInv (f i) hfi, ← rightInv (f j) hfj, heq]
  · intro x
    constructor
    · intro hx
      rcases (hmem (toFun x)).mp (mapP x hx) with ⟨i, hi⟩
      exact ⟨i, by dsimp only; rw [hi, leftInv x hx]⟩
    · rintro ⟨i, rfl⟩
      exact mapQ (f i) ((hmem (f i)).mpr ⟨i, rfl⟩)

private theorem getElem_inj_of_nodup {α : Type} :
    ∀ {L : List α}, L.Nodup → ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length),
      L[i] = L[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: xs, hnd, 0, 0, _, _, _ => rfl
  | a :: xs, hnd, 0, j + 1, _, hj, heq => by
    rcases List.nodup_cons.mp hnd with ⟨hnot, _⟩
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem : a ∈ xs := by rw [heq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
    exact absurd hmem hnot
  | a :: xs, hnd, i + 1, 0, hi, _, heq => by
    rcases List.nodup_cons.mp hnd with ⟨hnot, _⟩
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem : a ∈ xs := by rw [← heq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
    exact absurd hmem hnot
  | a :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    rcases List.nodup_cons.mp hnd with ⟨_, hxs⟩
    exact congrArg Nat.succ (getElem_inj_of_nodup hxs (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem HasCard.ofNodupList {α : Type} {P : α → Prop} (L : List α)
    (hnodup : L.Nodup) (hmem : ∀ x, P x ↔ x ∈ L) : HasCard P L.length := by
  refine ⟨fun i => L[i], ?_, ?_⟩
  · intro i j heq
    exact Fin.ext (getElem_inj_of_nodup hnodup i.isLt j.isLt heq)
  · intro x
    rw [hmem x, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, heq⟩
      exact ⟨⟨i, hi⟩, heq⟩
    · rintro ⟨i, heq⟩
      exact ⟨i.val, i.isLt, heq⟩

private theorem nodup_append_of {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h₂
  | cons a xs ih =>
    rcases List.nodup_cons.mp h₁ with ⟨ha, hxs⟩
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hxs (fun x hx => hdisj x (List.Mem.tail a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact ha h1
    · exact hdisj a (List.Mem.head xs) h2

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hinj hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, heq⟩
    exact ha (hinj heq ▸ hb)

theorem nodup_flatMap_pair {α β : Type} (la : List α) (f : α → List β)
    (ha : la.Nodup) (hf : ∀ a, (f a).Nodup) :
    (la.flatMap (fun a => (f a).map (fun b => (a, b)))).Nodup := by
  induction la with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rcases List.nodup_cons.mp ha with ⟨ha_not, hxs⟩
    simp only [List.flatMap_cons]
    refine nodup_append_of (nodup_map_of_inj (fun _ _ h => congrArg Prod.snd h) (hf a)) (ih hxs) ?_
    intro p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨b, _, rfl⟩
    rcases List.mem_flatMap.mp hp2 with ⟨a', ha', hmem⟩
    rcases List.mem_map.mp hmem with ⟨b', _, heq⟩
    have haeq : a' = a := congrArg Prod.fst heq
    exact ha_not (haeq ▸ ha')

/-- Every predicate on `VertexSet n` has a finite cardinality. -/
theorem exists_card_vertexSet : ∀ {n : Nat} (P : VertexSet n → Prop), ∃ k, HasCard P k
  | 0, P => by
    by_cases h : P (fun i => Fin.elim0 i)
    · exact ⟨1, HasCard.singleton (fun i => Fin.elim0 i) (fun W =>
        ⟨fun _ => funext (fun i => Fin.elim0 i), fun heq => heq ▸ h⟩)⟩
    · exact ⟨0, HasCard.empty (fun W hW => h (by
        have heq : W = fun i => Fin.elim0 i := funext (fun i => Fin.elim0 i)
        exact heq ▸ hW))⟩
  | n + 1, P => by
    let P0 : VertexSet n → Prop := fun W => P (Fin.cases false W)
    let P1 : VertexSet n → Prop := fun W => P (Fin.cases true W)
    rcases exists_card_vertexSet P0 with ⟨k0, hk0⟩
    rcases exists_card_vertexSet P1 with ⟨k1, hk1⟩
    let Q0 : VertexSet (n + 1) → Prop := fun W => P W ∧ W 0 = false
    let Q1 : VertexSet (n + 1) → Prop := fun W => P W ∧ W 0 = true
    have hQ0 : HasCard Q0 k0 := by
      refine HasCard.ofBijection (fun W => fun i : Fin n => W i.succ) (fun W => Fin.cases false W)
        ?_ ?_ ?_ ?_ hk0
      · intro W ⟨_, h0⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [h0]
        · intro j; rfl
      · intro W _; funext j; rfl
      · intro W ⟨hW, h0⟩
        show P (Fin.cases false (fun i : Fin n => W i.succ))
        have heq : Fin.cases false (fun i : Fin n => W i.succ) = W := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp [h0]
        exact heq ▸ hW
      · intro W hW; exact ⟨hW, rfl⟩
    have hQ1 : HasCard Q1 k1 := by
      refine HasCard.ofBijection (fun W => fun i : Fin n => W i.succ) (fun W => Fin.cases true W)
        ?_ ?_ ?_ ?_ hk1
      · intro W ⟨_, h0⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [h0]
        · intro j; rfl
      · intro W _; funext j; rfl
      · intro W ⟨hW, h0⟩
        show P (Fin.cases true (fun i : Fin n => W i.succ))
        have heq : Fin.cases true (fun i : Fin n => W i.succ) = W := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp [h0]
        exact heq ▸ hW
      · intro W hW; exact ⟨hW, rfl⟩
    refine ⟨k0 + k1, HasCard.disjointUnion ?_ ?_ hQ0 hQ1⟩
    · intro W
      cases h0 : W 0 <;> simp [Q0, Q1, h0]
    · intro W ⟨⟨_, h0⟩, ⟨_, h1⟩⟩
      rw [h0] at h1
      contradiction

/-- Exact cardinality of a predicate on `VertexSet n`. -/
noncomputable def countSets {n : Nat} (P : VertexSet n → Prop) : Nat :=
  Classical.choose (exists_card_vertexSet P)

theorem countSets_spec {n : Nat} (P : VertexSet n → Prop) : HasCard P (countSets P) :=
  Classical.choose_spec (exists_card_vertexSet P)

theorem countSets_eq {n : Nat} {P : VertexSet n → Prop} {k : Nat} (h : HasCard P k) :
    countSets P = k :=
  HasCard.unique (countSets_spec P) h

/-- `zfCoeffWhite G j` (`c_j`): number of successful initial white sets of size `j`. -/
noncomputable def zfCoeffWhite {n : Nat} (G : SimpleGraph n) (j : Nat) : Nat :=
  countSets (fun W : VertexSet n => card W = j ∧ CanForce G W)

/-- `zfPolyCoeff G k` (`z_k`): coefficient of `x^k` in the zero forcing polynomial `Z_G(x)`,
counting initial blue zero forcing sets of size `k`. -/
noncomputable def zfPolyCoeff {n : Nat} (G : SimpleGraph n) (k : Nat) : Nat :=
  countSets (fun B : VertexSet n => card B = k ∧ IsZeroForcingSet G B)

/-- The coefficient sequence `(z_0, z_1, ..., z_n)` of the zero forcing polynomial `Z_G(x)`. -/
noncomputable def zfPoly {n : Nat} (G : SimpleGraph n) : Fin (n + 1) → Nat :=
  fun k => zfPolyCoeff G k.val

/-- Reversal symmetry: `z_k = c_{n - k}` for all `k ≤ n`. -/
theorem zfPolyCoeff_eq_zfCoeffWhite {n : Nat} (G : SimpleGraph n) {k : Nat} (hk : k ≤ n) :
    zfPolyCoeff G k = zfCoeffWhite G (n - k) := by
  apply countSets_eq
  refine HasCard.ofBijection complSet complSet ?_ ?_ ?_ ?_ (countSets_spec _)
  · intro B _
    funext x; simp [complSet]
  · intro W _
    funext x; simp [complSet]
  · intro B ⟨hcard, hzf⟩
    have hsum := card_complSet B
    exact ⟨by omega, hzf⟩
  · intro W ⟨hcard, hcf⟩
    have hsum := card_complSet W
    have hcc : complSet (complSet W) = W := by funext x; simp [complSet]
    exact ⟨by omega, by unfold IsZeroForcingSet; rw [hcc]; exact hcf⟩

/-- Unimodality (allowing flat peaks) of a finite sequence `f : Fin m → Nat`. -/
def Unimodal {m : Nat} (f : Fin m → Nat) : Prop :=
  ∃ peak : Fin m,
    (∀ i j : Fin m, i ≤ j → j ≤ peak → f i ≤ f j) ∧
    (∀ i j : Fin m, peak ≤ i → i ≤ j → f j ≤ f i)

/-- A strict valley `f i > f j < f k` with `i < j < k` disproves unimodality. -/
theorem not_unimodal_of_valley {m : Nat} {f : Fin m → Nat}
    {i j k : Fin m} (hij : i < j) (hjk : j < k)
    (hdown : f j < f i) (hup : f j < f k) : ¬ Unimodal f := by
  rintro ⟨peak, hinc, hdec⟩
  by_cases hp : j ≤ peak
  · have := hinc i j (Nat.le_of_lt hij) hp
    omega
  · have hpk : peak ≤ j := Nat.le_of_not_ge hp
    have := hdec j k hpk (Nat.le_of_lt hjk)
    omega

end ZF4
