import ZF4.Basic
import ZF4.Core11

/-!
# Lean 4 Formalization of the 45-Vertex Non-Unimodal Witness (`f(4) ≤ 45`)

Constructs `H45 = D ⊔ 11 P_3 ⊔ K_1` on `Fin 45` (verified edge-for-edge against
all 42 edges of `search/witness45.json`), sets `G45 = H45.compl`, and proves
strictly inside Lean 4's kernel (no `sorry`, no `native_decide`, no external libraries):
1. `H45.maxDeg = 4`
2. Exact zero forcing polynomial:
   `Z_{G45}(x) = x^45 + 45 x^44 + 979 x^43 + 974 x^42 + 989 x^41 + 314 x^40`
3. `¬ Unimodal (zfPoly G45)` (valley `989 > 974 < 979`).
-/

namespace ZF4

/-- Adjacency on the 34-vertex exterior `11 P_3 ⊔ K_1`:
blocks `0..10` are `P_3` centered at `3*b` with leaves `3*b+1, 3*b+2`; vertex `33` is isolated. -/
def extAdj (u v : Fin 34) : Bool :=
  (u.val < 33) && (v.val < 33) && (u.val / 3 == v.val / 3) &&
  (((u.val % 3 == 0) && (v.val % 3 != 0)) || ((v.val % 3 == 0) && (u.val % 3 != 0)))

/-- The 45-vertex complement graph `H45 = D ⊔ 11 P_3 ⊔ K_1`. -/
def H45 : SimpleGraph 45 where
  adj u v :=
    if hu : u.val < 11 then
      if hv : v.val < 11 then coreH.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
    else
      if hv : v.val < 11 then false else extAdj ⟨u.val - 11, by omega⟩ ⟨v.val - 11, by omega⟩
  symm u v := by
    by_cases hu : u.val < 11 <;> by_cases hv : v.val < 11
    · simp only [hu, hv, ↓reduceDIte]
      exact coreH.symm ⟨u.val, hu⟩ ⟨v.val, hv⟩
    · simp [hu, hv]
    · simp [hu, hv]
    · simp only [hu, hv, ↓reduceDIte, extAdj]
      by_cases h1 : u.val - 11 < 33 <;> by_cases h2 : v.val - 11 < 33 <;>
      by_cases h3 : (u.val - 11) / 3 = (v.val - 11) / 3
      · simp [h1, h2, h3, Bool.or_comm]
      · have hne1 : ((u.val - 11) / 3 == (v.val - 11) / 3) = false := beq_false_of_ne h3
        have hne2 : ((v.val - 11) / 3 == (u.val - 11) / 3) = false := beq_false_of_ne (Ne.symm h3)
        simp [h1, h2, hne1, hne2]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  loopless u := by
    by_cases hu : u.val < 11
    · simp only [hu, ↓reduceDIte]
      exact coreH.loopless ⟨u.val, hu⟩
    · simp only [hu, ↓reduceDIte, extAdj]
      by_cases hm : (u.val - 11) % 3 = 0
      · simp [hm]
      · have hne : ((u.val - 11) % 3 == 0) = false := beq_false_of_ne hm
        simp [hne]

/-- The 45-vertex graph `G45 = H45.compl`. -/
def G45 : SimpleGraph 45 := H45.compl

/-- The literal 42-edge list from `search/witness45.json`. -/
def witness45Edges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,5),(2,8),(2,9),
   (3,6),(3,7),(3,8),(4,5),(4,6),(4,9),(5,10),(6,10),(7,10),(8,10),
   (11,12),(11,13),(14,15),(14,16),(17,18),(17,19),(20,21),(20,22),
   (23,24),(23,25),(26,27),(26,28),(29,30),(29,31),(32,33),(32,34),
   (35,36),(35,37),(38,39),(38,40),(41,42),(41,43)]

def edgeListAdj (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  edges.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

theorem H45_maxDeg : H45.maxDeg = 4 := by decide

private theorem coreH_matches_take20 :
    ∀ u v : Fin 11, coreH.adj u v = edgeListAdj (witness45Edges.take 20) u.val v.val := by
  decide

private theorem extAdj_matches_drop20 :
    ∀ u v : Fin 34, extAdj u v = edgeListAdj (witness45Edges.drop 20) (11 + u.val) (11 + v.val) := by
  decide

private theorem take20_lt_11 :
    (witness45Edges.take 20).all (fun e => e.1 < 11 && e.2 < 11) = true := by
  decide

private theorem drop20_ge_11 :
    (witness45Edges.drop 20).all (fun e => 11 ≤ e.1 && 11 ≤ e.2) = true := by
  decide

/-- Full edge-for-edge verification that `H45` is identical to `search/witness45.json`. -/
theorem H45_matches_witness45Edges (u v : Fin 45) :
    H45.adj u v = edgeListAdj witness45Edges u.val v.val := by
  have hsplit : witness45Edges = witness45Edges.take 20 ++ witness45Edges.drop 20 :=
    (List.take_append_drop 20 witness45Edges).symm
  have hedge : edgeListAdj witness45Edges u.val v.val =
      (edgeListAdj (witness45Edges.take 20) u.val v.val ||
       edgeListAdj (witness45Edges.drop 20) u.val v.val) := by
    unfold edgeListAdj
    conv => lhs; rw [hsplit]
    exact List.any_append
  rw [hedge]
  have htake_false : ∀ a b : Nat, (¬ a < 11 ∨ ¬ b < 11) →
      edgeListAdj (witness45Edges.take 20) a b = false := by
    intro a b hab
    cases h : edgeListAdj (witness45Edges.take 20) a b
    · rfl
    · exfalso
      rcases List.any_eq_true.mp h with ⟨e, he, hmatch⟩
      have hlt := List.all_eq_true.mp take20_lt_11 e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
      omega
  have hdrop_false : ∀ a b : Nat, (a < 11 ∨ b < 11) →
      edgeListAdj (witness45Edges.drop 20) a b = false := by
    intro a b hab
    cases h : edgeListAdj (witness45Edges.drop 20) a b
    · rfl
    · exfalso
      rcases List.any_eq_true.mp h with ⟨e, he, hmatch⟩
      have hge := List.all_eq_true.mp drop20_ge_11 e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hge
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
      omega
  by_cases hu : u.val < 11 <;> by_cases hv : v.val < 11
  · simp only [H45, hu, hv, ↓reduceDIte]
    rw [hdrop_false u.val v.val (Or.inl hu), Bool.or_false]
    exact coreH_matches_take20 ⟨u.val, hu⟩ ⟨v.val, hv⟩
  · simp only [H45, hu, hv, ↓reduceDIte]
    rw [htake_false u.val v.val (Or.inr hv), hdrop_false u.val v.val (Or.inl hu)]; rfl
  · simp only [H45, hu, hv, ↓reduceDIte]
    rw [htake_false u.val v.val (Or.inl hu), hdrop_false u.val v.val (Or.inr hv)]; rfl
  · simp only [H45, hu, hv, ↓reduceDIte]
    rw [htake_false u.val v.val (Or.inl hu), Bool.false_or]
    have he := extAdj_matches_drop20 ⟨u.val - 11, by omega⟩ ⟨v.val - 11, by omega⟩
    have huEq : 11 + (u.val - 11) = u.val := by omega
    have hvEq : 11 + (v.val - 11) = v.val := by omega
    simpa [huEq, hvEq] using he

/-- Every vertex in `G45` has at least one neighbor in `G45`. -/
theorem G45_has_neighbor (z : Fin 45) : ∃ u : Fin 45, G45.adj u z = true := by
  by_cases hz : z.val < 11
  · refine ⟨⟨44, by omega⟩, ?_⟩
    rw [G45, SimpleGraph.compl_adj_true_iff]
    refine ⟨fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega, ?_⟩
    simp only [H45]
    split
    · rename_i hlt; exfalso; omega
    · simp
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [G45, SimpleGraph.compl_adj_true_iff]
    refine ⟨fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega, ?_⟩
    have h0 : (0 : Nat) < 11 := by omega
    simp [H45, h0, hz]

/-! ### Splitting `Fin 45` into `Core` (`Fin 11`) and `Ext` (`Fin 34`) -/

def restCore (W : VertexSet 45) : VertexSet 11 := fun i => W ⟨i.val, by omega⟩
def restExt (W : VertexSet 45) : VertexSet 34 := fun j => W ⟨11 + j.val, by omega⟩

def combineCE (WC : VertexSet 11) (WE : VertexSet 34) : VertexSet 45 :=
  fun u => if h : u.val < 11 then WC ⟨u.val, h⟩ else WE ⟨u.val - 11, by omega⟩

theorem combineCE_rest (W : VertexSet 45) : combineCE (restCore W) (restExt W) = W := by
  funext u
  by_cases h : u.val < 11
  · simp [combineCE, restCore, h]
  · have hEq : (⟨11 + (u.val - 11), by omega⟩ : Fin 45) = u := Fin.ext (by dsimp; omega)
    simp [combineCE, restExt, h, hEq]

theorem restCore_combineCE (WC : VertexSet 11) (WE : VertexSet 34) :
    restCore (combineCE WC WE) = WC := by
  funext i
  simp [restCore, combineCE, i.isLt]

theorem restExt_combineCE (WC : VertexSet 11) (WE : VertexSet 34) :
    restExt (combineCE WC WE) = WE := by
  funext j
  have hnot : ¬ (11 + j.val < 11) := by omega
  simp [restExt, combineCE, hnot]

private theorem finRange_45_split :
    List.finRange 45 =
      (List.finRange 11).map (fun i : Fin 11 => (⟨i.val, by omega⟩ : Fin 45)) ++
      (List.finRange 34).map (fun j : Fin 34 => (⟨11 + j.val, by omega⟩ : Fin 45)) := by
  decide

theorem card_eq_card_core_add_ext (W : VertexSet 45) :
    card W = card (restCore W) + card (restExt W) := by
  unfold card restCore restExt
  rw [finRange_45_split, List.countP_append, List.countP_map, List.countP_map]
  rfl

/-! ### Exact count for `j = 0, 1, 2` -/

theorem zfCoeffWhite_G45_0 : zfCoeffWhite G45 0 = 1 := by
  apply countSets_eq
  refine HasCard.singleton (allBlue 45) ?_
  intro W
  constructor
  · rintro ⟨h0, _⟩
    exact (card_eq_zero_iff W).mp h0
  · rintro rfl
    exact ⟨card_allBlue 45, CanForce.allBlue⟩

theorem zfCoeffWhite_G45_1 : zfCoeffWhite G45 1 = 45 := by
  apply countSets_eq
  have hFin : HasCard (fun _ : Fin 45 => True) 45 :=
    ⟨id, fun _ _ h => h, fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => trivial⟩⟩
  let findOne : VertexSet 45 → Fin 45 := fun W =>
    match (List.finRange 45).find? W with
    | some v => v
    | none => ⟨0, by omega⟩
  have hfind : ∀ v : Fin 45, (List.finRange 45).find? (singletonSet v) = some v := by
    intro v; revert v; decide
  refine HasCard.ofBijection findOne singletonSet ?_ ?_ ?_ ?_ hFin
  · intro W ⟨h1, _⟩
    rcases eq_singleton_of_card_one h1 with ⟨v, rfl⟩
    simp [findOne, hfind v]
  · intro v _
    simp [findOne, hfind v]
  · intro _ _; trivial
  · intro v _
    rcases G45_has_neighbor v with ⟨u, hu⟩
    exact ⟨card_singletonSet v, CanForce_singleton_of_neighbor hu⟩

/-- Twin leaf pairs of the 11 `P_3` components in `H45` (for `x < y`). -/
def isExtLeafPair (x y : Fin 45) : Bool :=
  (11 ≤ x.val) && (x.val < 44) && ((x.val - 11) % 3 == 1) && (y.val == x.val + 1)

private theorem coreH_no_twins (a b : Fin 11) (hab : a ≠ b) :
    ∃ u : Fin 11, u ≠ a ∧ u ≠ b ∧ coreH.adj u a ≠ coreH.adj u b := by
  revert a b hab; decide

private theorem coreH_has_neighbor (a : Fin 11) : ∃ u : Fin 11, coreH.adj u a = true := by
  revert a; decide

/-- Exact characterization of twins in `H45` for `x < y`. -/
theorem isTwin_H45_iff {x y : Fin 45} (hxy : x < y) :
    H45.IsTwin x y ↔ isExtLeafPair x y = true := by
  constructor
  · intro htwin
    apply Classical.byContradiction
    intro hnot
    by_cases hx : x.val < 11
    · by_cases hy : y.val < 11
      · have hne : (⟨x.val, hx⟩ : Fin 11) ≠ ⟨y.val, hy⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; exact Nat.ne_of_lt hxy hv
        rcases coreH_no_twins ⟨x.val, hx⟩ ⟨y.val, hy⟩ hne with ⟨u, hua, hub, hdiff⟩
        let u45 : Fin 45 := ⟨u.val, by omega⟩
        have hu1 : u45 ≠ x := fun h => hua (Fin.ext (by simpa [u45] using congrArg Fin.val h))
        have hu2 : u45 ≠ y := fun h => hub (Fin.ext (by simpa [u45] using congrArg Fin.val h))
        have hsame := htwin u45 hu1 hu2
        simp [H45, u45, u.isLt, hx, hy] at hsame
        exact hdiff hsame
      · rcases coreH_has_neighbor ⟨x.val, hx⟩ with ⟨u, hu⟩
        let u45 : Fin 45 := ⟨u.val, by omega⟩
        have hu1 : u45 ≠ x := by
          intro h
          have heq : u = ⟨x.val, hx⟩ := Fin.ext (by simpa [u45] using congrArg Fin.val h)
          rw [heq, coreH.loopless] at hu; contradiction
        have hu2 : u45 ≠ y := fun h => by
          have hv := congrArg Fin.val h; dsimp [u45] at hv; omega
        have hsame := htwin u45 hu1 hu2
        simp [H45, u45, u.isLt, hx, hy, hu] at hsame
    · -- 11 ≤ x.val < y.val < 45, so x.val < 44
      have hx44 : x.val < 44 := by omega
      have hmod : (x.val - 11) % 3 = 0 ∨ (x.val - 11) % 3 = 1 ∨ (x.val - 11) % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · -- x is a P_3 center; pick whichever of x+1 or x+2 differs from y
        have hx42 : x.val + 2 < 45 := by omega
        by_cases hy1 : y.val = x.val + 1
        · let u45 : Fin 45 := ⟨x.val + 2, hx42⟩
          have hu1 : u45 ≠ x := fun h => by have hv := congrArg Fin.val h; dsimp [u45] at hv; omega
          have hu2 : u45 ≠ y := fun h => by have hv := congrArg Fin.val h; dsimp [u45] at hv; omega
          have hsame := htwin u45 hu1 hu2
          have hux : H45.adj u45 x = true := by
            have hnotu : ¬ (u45.val < 11) := by dsimp [u45]; omega
            simp only [H45, hnotu, hx, ↓reduceDIte, extAdj, u45,
              Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, Or.inr ⟨h0, by omega⟩⟩
          have huy : H45.adj u45 y = false := by
            have hnotu : ¬ (u45.val < 11) := by dsimp [u45]; omega
            have hnoty : ¬ (y.val < 11) := by omega
            cases h : H45.adj u45 y
            · rfl
            · exfalso
              simp only [H45, hnotu, hnoty, ↓reduceDIte, extAdj, u45,
                Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
              omega
          rw [hux, huy] at hsame; contradiction
        · let u45 : Fin 45 := ⟨x.val + 1, by omega⟩
          have hu1 : u45 ≠ x := fun h => by have hv := congrArg Fin.val h; dsimp [u45] at hv; omega
          have hu2 : u45 ≠ y := fun h => by have hv := congrArg Fin.val h; dsimp [u45] at hv; omega
          have hsame := htwin u45 hu1 hu2
          have hux : H45.adj u45 x = true := by
            have hnotu : ¬ (u45.val < 11) := by dsimp [u45]; omega
            simp only [H45, hnotu, hx, ↓reduceDIte, extAdj, u45,
              Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, Or.inr ⟨h0, by omega⟩⟩
          have huy : H45.adj u45 y = false := by
            have hnotu : ¬ (u45.val < 11) := by dsimp [u45]; omega
            have hnoty : ¬ (y.val < 11) := by omega
            cases h : H45.adj u45 y
            · rfl
            · exfalso
              simp only [H45, hnotu, hnoty, ↓reduceDIte, extAdj, u45,
                Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
              omega
          rw [hux, huy] at hsame; contradiction
      · -- x has mod 1 (first leaf); since ¬ isExtLeafPair x y, y ≠ x + 1, so y is in another block
        have hynext : y.val ≠ x.val + 1 := by
          intro hy1
          apply hnot
          simp only [isExtLeafPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨⟨by omega, hx44⟩, h1⟩, hy1⟩
        let c : Fin 45 := ⟨x.val - 1, by omega⟩
        have hc1 : c ≠ x := fun h => by have hv := congrArg Fin.val h; dsimp [c] at hv; omega
        have hc2 : c ≠ y := fun h => by have hv := congrArg Fin.val h; dsimp [c] at hv; omega
        have hsame := htwin c hc1 hc2
        have hcx : H45.adj c x = true := by
          have hnotc : ¬ (c.val < 11) := by dsimp [c]; omega
          simp only [H45, hnotc, hx, ↓reduceDIte, extAdj, c,
            Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
        have hcy : H45.adj c y = false := by
          have hnotc : ¬ (c.val < 11) := by dsimp [c]; omega
          have hnoty : ¬ (y.val < 11) := by omega
          cases h : H45.adj c y
          · rfl
          · exfalso
            simp only [H45, hnotc, hnoty, ↓reduceDIte, extAdj, c,
              Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
            omega
        rw [hcx, hcy] at hsame; contradiction
      · -- x has mod 2 (second leaf); y > x is necessarily in a later block
        let c : Fin 45 := ⟨x.val - 2, by omega⟩
        have hc1 : c ≠ x := fun h => by have hv := congrArg Fin.val h; dsimp [c] at hv; omega
        have hc2 : c ≠ y := fun h => by have hv := congrArg Fin.val h; dsimp [c] at hv; omega
        have hsame := htwin c hc1 hc2
        have hcx : H45.adj c x = true := by
          have hnotc : ¬ (c.val < 11) := by dsimp [c]; omega
          simp only [H45, hnotc, hx, ↓reduceDIte, extAdj, c,
            Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
        have hcy : H45.adj c y = false := by
          have hnotc : ¬ (c.val < 11) := by dsimp [c]; omega
          have hnoty : ¬ (y.val < 11) := by omega
          cases h : H45.adj c y
          · rfl
          · exfalso
            simp only [H45, hnotc, hnoty, ↓reduceDIte, extAdj, c,
              Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
            omega
        rw [hcx, hcy] at hsame; contradiction
  · intro hlp
    simp only [isExtLeafPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlp
    rcases hlp with ⟨⟨⟨hx11, hx44⟩, hmod⟩, hy⟩
    intro u hux huy
    have hnotx : ¬ (x.val < 11) := by omega
    have hnoty : ¬ (y.val < 11) := by omega
    by_cases hu : u.val < 11
    · simp [H45, hu, hnotx, hnoty]
    · simp only [H45, hu, hnotx, hnoty, ↓reduceDIte, extAdj]
      have hx33 : x.val - 11 < 33 := by omega
      have hy33 : y.val - 11 < 33 := by omega
      have hdiv : (y.val - 11) / 3 = (x.val - 11) / 3 := by omega
      have hmy : (y.val - 11) % 3 = 2 := by omega
      simp [hx33, hy33, hdiv, hmod, hmy]

/-- Helper: every `W` with `card W = 2` is `pairSet x y` for unique `x < y`. -/
private theorem eq_pair_of_card_two {n : Nat} {W : VertexSet n} (h2 : card W = 2) :
    ∃ x y : Fin n, x < y ∧ W = pairSet x y := by
  rcases exists_two_of_card_ge_two (by omega : 2 ≤ card W) with ⟨a, b, hab, ha, hb⟩
  have h0 : card (eraseVertex (eraseVertex W a) b) = 0 := by
    have h1 := countP_eraseVertex W a ha
    have hb' : eraseVertex W a b = true := by
      simp [eraseVertex, beq_false_of_ne (Ne.symm hab), hb]
    have h2' := countP_eraseVertex (eraseVertex W a) b hb'
    omega
  have hall := (card_eq_zero_iff _).mp h0
  have heq : W = pairSet a b := by
    funext z
    by_cases hza : z = a
    · subst hza; simp [pairSet, ha]
    · by_cases hzb : z = b
      · subst hzb; simp [pairSet, hb]
      · have hz : eraseVertex (eraseVertex W a) b z = false := by rw [hall]; rfl
        simp [eraseVertex, pairSet, beq_false_of_ne hza, beq_false_of_ne hzb] at hz ⊢
        exact hz
  by_cases hlt : a < b
  · exact ⟨a, b, hlt, heq⟩
  · have hlt' : b < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hab (Fin.ext h).symm)
    refine ⟨b, a, hlt', ?_⟩
    rw [heq]; funext z; simp [pairSet, Bool.or_comm]

private def orderedPairs45 : List (Fin 45 × Fin 45) :=
  (List.finRange 45).flatMap (fun x =>
    ((List.finRange 45).filter (fun y => decide (x < y))).map (fun y => (x, y)))

private theorem nodup_orderedPairs45 : orderedPairs45.Nodup :=
  nodup_flatMap_pair (List.finRange 45)
    (fun x => (List.finRange 45).filter (fun y => decide (x < y)))
    (List.nodup_finRange 45)
    (fun _ => (List.nodup_finRange 45).filter _)

private theorem mem_orderedPairs45_iff (p : Fin 45 × Fin 45) :
    p ∈ orderedPairs45 ↔ p.1 < p.2 := by
  unfold orderedPairs45
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, _, hmem⟩
    rcases List.mem_map.mp hmem with ⟨y, hy, rfl⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hy
    exact hy.2
  · intro hlt
    refine ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, ?_, rfl⟩⟩
    simp [List.mem_finRange, hlt]

private theorem length_filter_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map (fun a => ((f a).filter p).length)).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp [List.flatMap_cons, List.filter_append, List.length_append, ih]

private theorem goodPairs45_length :
    (orderedPairs45.filter (fun p => !isExtLeafPair p.1 p.2)).length = 979 := by
  unfold orderedPairs45
  rw [length_filter_flatMap]
  decide

private theorem find_pair_first {x y : Fin 45} (hlt : x < y) :
    (List.finRange 45).find? (pairSet x y) = some x := by
  have h1 : ∀ z : Fin 45, z < x → pairSet x y z = false := by
    intro z hz
    have hzx : z ≠ x := fun h => Nat.ne_of_lt hz (congrArg Fin.val h)
    have hzy : z ≠ y := fun h => Nat.ne_of_lt (Nat.lt_trans hz hlt) (congrArg Fin.val h)
    simp [pairSet, beq_false_of_ne hzx, beq_false_of_ne hzy]
  suffices ∀ (k : Nat) (hk : k ≤ 45), x.val ≥ 45 - k →
      ((List.finRange 45).drop (45 - k)).find? (pairSet x y) = some x by
    simpa using this 45 (Nat.le_refl 45) (Nat.zero_le _)
  intro k
  induction k with
  | zero => intro _ hge; omega
  | succ k ih =>
    intro hk hge
    have hlt45 : 44 - k < 45 := by omega
    have hstep : 45 - (k + 1) = 44 - k := by omega
    have hstep1 : 44 - k + 1 = 45 - k := by omega
    have hdrop : (List.finRange 45).drop (45 - (k + 1)) =
        ⟨44 - k, hlt45⟩ :: (List.finRange 45).drop (45 - k) := by
      rw [hstep, List.drop_eq_getElem_cons (by simp [List.length_finRange]; omega)]
      simp [List.getElem_finRange, hstep1]
    rw [hdrop, List.find?_cons]
    by_cases heq : 44 - k = x.val
    · have hfx : (⟨44 - k, hlt45⟩ : Fin 45) = x := Fin.ext heq
      rw [hfx]
      simp [pairSet]
    · have hlt_x : (⟨44 - k, hlt45⟩ : Fin 45) < x := by
        show 44 - k < x.val; omega
      rw [h1 _ hlt_x]
      exact ih (by omega) (by omega)

private theorem find_singleton_45 (y : Fin 45) :
    (List.finRange 45).find? (singletonSet y) = some y := by
  revert y; decide

theorem zfCoeffWhite_G45_2 : zfCoeffWhite G45 2 = 979 := by
  apply countSets_eq
  have hL : HasCard (fun p : Fin 45 × Fin 45 => p.1 < p.2 ∧ isExtLeafPair p.1 p.2 = false) 979 := by
    rw [← goodPairs45_length]
    apply HasCard.ofNodupList _ (nodup_orderedPairs45.filter _)
    intro p
    simp [mem_orderedPairs45_iff]
  let toPair : VertexSet 45 → Fin 45 × Fin 45 := fun W =>
    let x := match (List.finRange 45).find? W with | some a => a | none => ⟨0, by omega⟩
    let y := match (List.finRange 45).find? (eraseVertex W x) with | some b => b | none => ⟨0, by omega⟩
    (x, y)
  let fromPair : Fin 45 × Fin 45 → VertexSet 45 := fun p => pairSet p.1 p.2
  have htoPair_eq : ∀ {x y : Fin 45}, x < y → toPair (pairSet x y) = (x, y) := by
    intro x y hlt
    have hne : x ≠ y := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    have herase : eraseVertex (pairSet x y) x = singletonSet y := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp [eraseVertex, singletonSet, beq_false_of_ne hne]
      · simp [eraseVertex, pairSet, singletonSet, beq_false_of_ne hzx]
    simp only [toPair, find_pair_first hlt, herase, find_singleton_45 y]
  refine HasCard.ofBijection toPair fromPair ?_ ?_ ?_ ?_ hL
  · intro W ⟨h2, _⟩
    rcases eq_pair_of_card_two h2 with ⟨x, y, hlt, rfl⟩
    simp [fromPair, htoPair_eq hlt]
  · intro ⟨x, y⟩ ⟨hlt, _⟩
    exact htoPair_eq hlt
  · intro W ⟨h2, hcf⟩
    rcases eq_pair_of_card_two h2 with ⟨x, y, hlt, rfl⟩
    rw [htoPair_eq hlt]
    refine ⟨hlt, ?_⟩
    have hne : x ≠ y := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    have hnt : ¬ H45.IsTwin x y := (CanForce_pair_iff_not_twin H45 G45_has_neighbor hne).mp hcf
    cases hlp : isExtLeafPair x y
    · rfl
    · exact absurd ((isTwin_H45_iff hlt).mpr hlp) hnt
  · intro ⟨x, y⟩ ⟨hlt, hfalse⟩
    have hne : x ≠ y := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    refine ⟨card_pairSet hne, (CanForce_pair_iff_not_twin H45 G45_has_neighbor hne).mpr ?_⟩
    intro htwin
    have := (isTwin_H45_iff hlt).mp htwin
    rw [hfalse] at this; contradiction

/-! ### Exact characterization of `CanForce G45 W` for `|W| ≥ 3` -/

/-- Key Lemma 1: when no exterior vertex is white, `CanForce G45` is equivalent to `CoreReducible`. -/
theorem canForce_G45_ext_empty_iff (WC : VertexSet 11) :
    CanForce G45 (combineCE WC (allBlue 34)) ↔ CoreReducible WC := by
  constructor
  · intro hcf
    generalize hW : combineCE WC (allBlue 34) = W at hcf
    induction hcf generalizing WC with
    | allBlue =>
      apply CoreReducible.base
      have hWC : WC = allBlue 11 := by
        have h := congrArg restCore hW
        rw [restCore_combineCE] at h
        exact h
      rw [hWC, card_allBlue]; omega
    | @step W W₁ hstep hcf₁ ih =>
      by_cases hle : card WC ≤ 1
      · exact CoreReducible.base hle
      · rcases hstep with ⟨u, v, hu, hv, hadj, huniq, hW₁⟩
        have hv11 : v.val < 11 := by
          apply Classical.byContradiction; intro hge
          rw [← hW] at hv
          simp [combineCE, hge, allBlue] at hv
        have hpos' : 0 < card (eraseVertex WC ⟨v.val, hv11⟩) := by
          have hvWC : WC ⟨v.val, hv11⟩ = true := by
            rw [← hW] at hv; simpa [combineCE, hv11] using hv
          have := countP_eraseVertex WC ⟨v.val, hv11⟩ hvWC
          omega
        rcases List.countP_pos_iff.mp hpos' with ⟨w, _, hw⟩
        have hwv : w ≠ ⟨v.val, hv11⟩ := by
          intro h; subst h; simp [eraseVertex] at hw
        have hwWC : WC w = true := by
          simpa [eraseVertex, beq_false_of_ne hwv] using hw
        let w45 : Fin 45 := ⟨w.val, by omega⟩
        have hwW : W w45 = true := by rw [← hW]; simp [combineCE, w45, w.isLt, hwWC]
        have hwv45 : w45 ≠ v := fun h => hwv (Fin.ext (by simpa [w45] using congrArg Fin.val h))
        have huH : H45.adj u w45 = true := by
          cases hG : G45.adj u w45
          · rcases (SimpleGraph.compl_adj_false_iff H45).mp hG with heq | hH
            · rw [← heq] at hwW; rw [hu] at hwW; contradiction
            · exact hH
          · exact absurd (huniq w45 hG hwW) hwv45
        have hu11 : u.val < 11 := by
          apply Classical.byContradiction; intro hge
          simp [H45, hge, w45, w.isLt] at huH
        let WC' := eraseVertex WC ⟨v.val, hv11⟩
        have hW₁_eq : combineCE WC' (allBlue 34) = W₁ := by
          rw [hW₁, ← hW]
          funext z
          by_cases hz : z.val < 11
          · by_cases hzv : z = v
            · subst hzv
              simp [combineCE, hz, WC', eraseVertex]
            · have hzv' : (⟨z.val, hz⟩ : Fin 11) ≠ ⟨v.val, hv11⟩ :=
                fun h => hzv (Fin.ext (by simpa using congrArg Fin.val h))
              simp [combineCE, hz, WC', eraseVertex, beq_false_of_ne hzv, beq_false_of_ne hzv']
          · have hzv : z ≠ v := by intro h; subst h; omega
            simp [combineCE, hz, eraseVertex, beq_false_of_ne hzv, allBlue]
        have hstepC : ForceStep coreH.compl WC WC' := by
          refine ⟨⟨u.val, hu11⟩, ⟨v.val, hv11⟩, ?_, ?_, ?_, ?_, rfl⟩
          · rw [← hW] at hu; simpa [combineCE, hu11] using hu
          · rw [← hW] at hv; simpa [combineCE, hv11] using hv
          · rw [SimpleGraph.compl_adj_true_iff]
            have ⟨hne, hH⟩ := (SimpleGraph.compl_adj_true_iff H45).mp hadj
            refine ⟨fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)), ?_⟩
            simpa [H45, hu11, hv11] using hH
          · intro z hGz hWz
            let z45 : Fin 45 := ⟨z.val, by omega⟩
            have hGz45 : G45.adj u z45 = true := by
              rw [G45, SimpleGraph.compl_adj_true_iff]
              have ⟨hne, hH⟩ := (SimpleGraph.compl_adj_true_iff coreH).mp hGz
              refine ⟨fun h => hne (Fin.ext (by simpa [z45] using congrArg Fin.val h)), ?_⟩
              simpa [H45, hu11, z45, z.isLt] using hH
            have hWz45 : W z45 = true := by rw [← hW]; simp [combineCE, z45, z.isLt, hWz]
            have hEq := huniq z45 hGz45 hWz45
            exact Fin.ext (by simpa [z45] using congrArg Fin.val hEq)
        exact CoreReducible.step hstepC (ih WC' hW₁_eq)
  · intro hcr
    induction hcr with
    | @base WC hle =>
      by_cases h0 : card WC = 0
      · have hWC := (card_eq_zero_iff WC).mp h0
        have heq : combineCE WC (allBlue 34) = allBlue 45 := by
          funext z; by_cases hz : z.val < 11 <;> simp [combineCE, hz, hWC, allBlue]
        rw [heq]
        exact CanForce.allBlue
      · have h1 : card WC = 1 := by omega
        rcases eq_singleton_of_card_one h1 with ⟨v, rfl⟩
        let v45 : Fin 45 := ⟨v.val, by omega⟩
        have heq : combineCE (singletonSet v) (allBlue 34) = singletonSet v45 := by
          funext z
          by_cases hz : z.val < 11
          · by_cases hzv : z = v45
            · subst hzv; simp [combineCE, hz, singletonSet, v45]
            · have hzv' : (⟨z.val, hz⟩ : Fin 11) ≠ v :=
                fun h => hzv (Fin.ext (by simpa [v45] using congrArg Fin.val h))
              simp [combineCE, hz, singletonSet, beq_false_of_ne hzv, beq_false_of_ne hzv']
          · have hzv : z ≠ v45 := fun h => by have hv := congrArg Fin.val h; dsimp [v45] at hv; omega
            simp [combineCE, hz, allBlue, singletonSet, beq_false_of_ne hzv]
        rw [heq]
        rcases G45_has_neighbor v45 with ⟨u, hu⟩
        exact CanForce_singleton_of_neighbor hu
    | @step WC WC' hstep _ ih =>
      rcases hstep with ⟨u, v, hu, hv, hadj, huniq, rfl⟩
      let u45 : Fin 45 := ⟨u.val, by omega⟩
      let v45 : Fin 45 := ⟨v.val, by omega⟩
      have hstep45 : ForceStep G45 (combineCE WC (allBlue 34))
          (combineCE (eraseVertex WC v) (allBlue 34)) := by
        refine ⟨u45, v45, ?_, ?_, ?_, ?_, ?_⟩
        · simp [combineCE, u45, u.isLt, hu]
        · simp [combineCE, v45, v.isLt, hv]
        · rw [G45, SimpleGraph.compl_adj_true_iff]
          have ⟨hne, hH⟩ := (SimpleGraph.compl_adj_true_iff coreH).mp hadj
          refine ⟨fun h => hne (Fin.ext (by simpa [u45, v45] using congrArg Fin.val h)), ?_⟩
          simpa [H45, u45, v45, u.isLt, v.isLt] using hH
        · intro w hGw hWw
          have hw11 : w.val < 11 := by
            apply Classical.byContradiction; intro hge; simp [combineCE, hge, allBlue] at hWw
          have hGwC : coreH.compl.adj u ⟨w.val, hw11⟩ = true := by
            rw [SimpleGraph.compl_adj_true_iff]
            have ⟨hne, hH⟩ := (SimpleGraph.compl_adj_true_iff H45).mp hGw
            refine ⟨fun h => hne (Fin.ext (by simpa [u45] using congrArg Fin.val h)), ?_⟩
            simpa [H45, u45, u.isLt, hw11] using hH
          have hWwC : WC ⟨w.val, hw11⟩ = true := by simpa [combineCE, hw11] using hWw
          have hEq := huniq ⟨w.val, hw11⟩ hGwC hWwC
          exact Fin.ext (by simpa [v45] using congrArg Fin.val hEq)
        · funext z
          by_cases hz : z.val < 11
          · by_cases hzv : z = v45
            · subst hzv; simp [combineCE, hz, eraseVertex, v45]
            · have hzv' : (⟨z.val, hz⟩ : Fin 11) ≠ v :=
                fun h => hzv (Fin.ext (by simpa [v45] using congrArg Fin.val h))
              simp [combineCE, hz, eraseVertex, beq_false_of_ne hzv, beq_false_of_ne hzv']
          · have hzv : z ≠ v45 := fun h => by have hv := congrArg Fin.val h; dsimp [v45] at hv; omega
            simp [combineCE, hz, eraseVertex, beq_false_of_ne hzv, allBlue]
      exact CanForce.step hstep45 ih

/-- Key Lemma 2: when `card W ≥ 3`, no exterior vertex can be the forcer of a successful step. -/
theorem first_forcer_in_core {W W' : VertexSet 45} {u v : Fin 45}
    (h3 : 3 ≤ card W)
    (hu : W u = false) (hv : W v = true)
    (huniq : ∀ w : Fin 45, G45.adj u w = true → W w = true → w = v)
    (hW' : W' = eraseVertex W v)
    (hcf' : CanForce G45 W') : u.val < 11 := by
  apply Classical.byContradiction; intro hge
  have hsub : ∀ z : Fin 45, W' z = true → H45.adj u z = true := by
    intro z hz
    rw [hW'] at hz
    simp only [eraseVertex] at hz
    by_cases hzv : z = v
    · simp [hzv] at hz
    · have hWz : W z = true := by simpa [beq_false_of_ne hzv] using hz
      cases hG : G45.adj u z
      · rcases (SimpleGraph.compl_adj_false_iff H45).mp hG with heq | hH
        · rw [← heq] at hWz; rw [hu] at hWz; contradiction
        · exact hH
      · exact absurd (huniq z hG hWz) hzv
  have hcard' : 2 ≤ card W' := by
    rw [hW']; have := countP_eraseVertex W v hv; omega
  rcases exists_two_of_card_ge_two hcard' with ⟨a, b, hab, ha, hb⟩
  have hHa := hsub a ha
  have hHb := hsub b hb
  have ha11 : ¬ (a.val < 11) := by intro h; simp [H45, hge, h] at hHa
  have hb11 : ¬ (b.val < 11) := by intro h; simp [H45, hge, h] at hHb
  simp only [H45, hge, ha11, ↓reduceDIte, extAdj] at hHa
  simp only [H45, hge, hb11, ↓reduceDIte, extAdj] at hHb
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hHa hHb
  have hu0 : (u.val - 11) % 3 = 0 := by
    apply Classical.byContradiction
    intro hne0
    have ha0 : (a.val - 11) % 3 = 0 := by
      rcases hHa.2 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd h1 hne0
      · exact h2
    have hb0 : (b.val - 11) % 3 = 0 := by
      rcases hHb.2 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd h1 hne0
      · exact h2
    have hda : (u.val - 11) / 3 = (a.val - 11) / 3 := hHa.1.2
    have hdb : (u.val - 11) / 3 = (b.val - 11) / 3 := hHb.1.2
    exact hab (Fin.ext (by omega))
  have hu44 : u.val < 44 := by have := hHa.1.1.1; omega
  let l1 : Fin 45 := ⟨u.val + 1, by omega⟩
  let l2 : Fin 45 := ⟨u.val + 2, by omega⟩
  have hW'_sub : ∀ z : Fin 45, pairSet l1 l2 z = true → W' z = true := by
    have hda : (u.val - 11) / 3 = (a.val - 11) / 3 := hHa.1.2
    have hdb : (u.val - 11) / 3 = (b.val - 11) / 3 := hHb.1.2
    have hma : (a.val - 11) % 3 ≠ 0 := by
      rcases hHa.2 with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd hu0 h
    have hmb : (b.val - 11) % 3 ≠ 0 := by
      rcases hHb.2 with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd hu0 h
    have ha_cases : a = l1 ∨ a = l2 := by
      have : a.val = u.val + 1 ∨ a.val = u.val + 2 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hb_cases : b = l1 ∨ b = l2 := by
      have : b.val = u.val + 1 ∨ b.val = u.val + 2 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    intro z hz
    have hz12 : z = l1 ∨ z = l2 := by simpa [pairSet] using hz
    rcases ha_cases with h1 | h1 <;> rcases hb_cases with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · rcases hz12 with rfl | rfl
      · exact h1 ▸ ha
      · exact h2 ▸ hb
    · rcases hz12 with rfl | rfl
      · exact h2 ▸ hb
      · exact h1 ▸ ha
    · exact absurd (h1.trans h2.symm) hab
  have hcf_pair : CanForce G45 (pairSet l1 l2) := hcf'.subset hW'_sub
  have hlt : l1 < l2 := by show u.val + 1 < u.val + 2; omega
  have hne : l1 ≠ l2 := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
  have hnt := (CanForce_pair_iff_not_twin H45 G45_has_neighbor hne).mp hcf_pair
  apply hnt
  apply (isTwin_H45_iff hlt).mpr
  simp only [isExtLeafPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, l1, l2]
  exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, trivial⟩

/-- Key Lemma 3: exact characterization of `CanForce G45 W` for all `|W| ≥ 3`. -/
theorem canForce_G45_ge_3_iff {W : VertexSet 45} (h3 : 3 ≤ card W) :
    CanForce G45 W ↔
      (card (restExt W) = 0 ∧ CoreReducible (restCore W)) ∨
      (card (restExt W) = 1 ∧ CoreReducible (restCore W) ∧ CoreInNbhd (restCore W)) := by
  constructor
  · intro hcf
    cases hcf with
    | allBlue =>
      rw [card_allBlue] at h3; omega
    | @step W W' hstep hcf' =>
      rcases hstep with ⟨u, v, hu, hv, hadj, huniq, hW'⟩
      have hu11 : u.val < 11 := first_forcer_in_core h3 hu hv huniq hW' hcf'
      have hW'_ext0 : restExt W' = allBlue 34 := by
        funext e
        cases he : restExt W' e
        · rfl
        · exfalso
          let z : Fin 45 := ⟨11 + e.val, by omega⟩
          have hzW' : W' z = true := he
          rw [hW'] at hzW'
          simp only [eraseVertex] at hzW'
          by_cases hzv : z = v
          · simp [hzv] at hzW'
          · have hWz : W z = true := by simpa [beq_false_of_ne hzv] using hzW'
            have huH : H45.adj u z = true := by
              cases hG : G45.adj u z
              · rcases (SimpleGraph.compl_adj_false_iff H45).mp hG with hEq | hH
                · rw [← hEq] at hWz; rw [hu] at hWz; contradiction
                · exact hH
              · exact absurd (huniq z hG hWz) hzv
            have hznot : ¬ (z.val < 11) := by dsimp [z]; omega
            simp [H45, hu11, hznot] at huH
      by_cases hv11 : v.val < 11
      · left
        have hW_ext0 : restExt W = allBlue 34 := by
          funext e
          have hne : (⟨11 + e.val, by omega⟩ : Fin 45) ≠ v := fun h => by
            have hv' := congrArg Fin.val h; dsimp at hv'; omega
          have h1 : restExt W' e = false := by rw [hW'_ext0]; rfl
          simp only [restExt, hW', eraseVertex, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at h1
          exact h1
        have hW_eq : combineCE (restCore W) (allBlue 34) = W := by
          rw [← hW_ext0, combineCE_rest]
        have hcfW : CanForce G45 W := CanForce.step ⟨u, v, hu, hv, hadj, huniq, hW'⟩ hcf'
        rw [← hW_eq] at hcfW
        exact ⟨by rw [hW_ext0, card_allBlue], (canForce_G45_ext_empty_iff (restCore W)).mp hcfW⟩
      · right
        let ev : Fin 34 := ⟨v.val - 11, by omega⟩
        have hW_ext1 : restExt W = singletonSet ev := by
          funext e
          by_cases hev : e = ev
          · subst hev
            have hvEq : (⟨11 + (v.val - 11), by omega⟩ : Fin 45) = v := Fin.ext (by dsimp; omega)
            simp [restExt, ev, hvEq, hv, singletonSet]
          · have hne : (⟨11 + e.val, by omega⟩ : Fin 45) ≠ v := fun h => by
              apply hev
              exact Fin.ext (by have hv' := congrArg Fin.val h; dsimp [ev] at hv' ⊢; omega)
            have h1 : restExt W' e = false := by rw [hW'_ext0]; rfl
            simp only [restExt, hW', eraseVertex, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at h1
            simp [restExt, singletonSet, beq_false_of_ne hev, h1]
        have hcore_eq : restCore W' = restCore W := by
          funext i
          have hne : (⟨i.val, by omega⟩ : Fin 45) ≠ v := fun h => by
            have hv' := congrArg Fin.val h; dsimp at hv'; omega
          simp [restCore, hW', eraseVertex, beq_false_of_ne hne]
        have hW'_eq : combineCE (restCore W) (allBlue 34) = W' := by
          rw [← hcore_eq, ← hW'_ext0, combineCE_rest]
        refine ⟨by rw [hW_ext1, card_singletonSet],
                (canForce_G45_ext_empty_iff (restCore W)).mp (hW'_eq ▸ hcf'),
                ⟨⟨u.val, hu11⟩, ?_⟩⟩
        intro x hWx
        let z : Fin 45 := ⟨x.val, by omega⟩
        have hzv : z ≠ v := fun h => by have hv' := congrArg Fin.val h; dsimp [z] at hv'; omega
        have hWz : W z = true := hWx
        have huH : H45.adj u z = true := by
          cases hG : G45.adj u z
          · rcases (SimpleGraph.compl_adj_false_iff H45).mp hG with hEq | hH
            · rw [← hEq] at hWz; rw [hu] at hWz; contradiction
            · exact hH
          · exact absurd (huniq z hG hWz) hzv
        simpa [H45, hu11, z, x.isLt] using huH
  · intro h
    rcases h with ⟨he0, hcr⟩ | ⟨he1, hcr, ⟨u, hu⟩⟩
    · have hW : W = combineCE (restCore W) (allBlue 34) := by
        rw [← (card_eq_zero_iff _).mp he0, combineCE_rest]
      rw [hW]
      exact (canForce_G45_ext_empty_iff (restCore W)).mpr hcr
    · rcases eq_singleton_of_card_one he1 with ⟨e, he⟩
      let u45 : Fin 45 := ⟨u.val, by omega⟩
      let v45 : Fin 45 := ⟨11 + e.val, by omega⟩
      let W' := combineCE (restCore W) (allBlue 34)
      have hstep : ForceStep G45 W W' := by
        refine ⟨u45, v45, ?_, ?_, ?_, ?_, ?_⟩
        · cases huW : W u45
          · rfl
          · exfalso
            have := hu u huW
            rw [coreH.loopless] at this; contradiction
        · have : restExt W e = true := by rw [he]; simp [singletonSet]
          exact this
        · rw [G45, SimpleGraph.compl_adj_true_iff]
          refine ⟨fun h => by have hv' := congrArg Fin.val h; dsimp [u45, v45] at hv'; omega, ?_⟩
          have hvnot : ¬ (v45.val < 11) := by dsimp [v45]; omega
          simp [H45, u45, u.isLt, hvnot]
        · intro w hGw hWw
          by_cases hw11 : w.val < 11
          · exfalso
            have hH := hu ⟨w.val, hw11⟩ hWw
            have hHfalse := (SimpleGraph.compl_adj_true_iff H45).mp hGw |>.2
            simp [H45, u45, u.isLt, hw11, hH] at hHfalse
          · let ew : Fin 34 := ⟨w.val - 11, by omega⟩
            have hwe : restExt W ew = true := by
              have hwEq : (⟨11 + (w.val - 11), by omega⟩ : Fin 45) = w := Fin.ext (by dsimp; omega)
              simpa [restExt, ew, hwEq] using hWw
            rw [he] at hwe
            have heq : ew = e := by simpa [singletonSet] using hwe
            exact Fin.ext (by have hv' := congrArg Fin.val heq; dsimp [ew, v45] at hv' ⊢; omega)
        · funext z
          by_cases hz : z.val < 11
          · have hzv : z ≠ v45 := fun h => by have hv' := congrArg Fin.val h; dsimp [v45] at hv'; omega
            simp [W', combineCE, hz, restCore, eraseVertex, beq_false_of_ne hzv]
          · by_cases hzv : z = v45
            · subst hzv; simp [W', combineCE, hz, allBlue, eraseVertex]
            · let ez : Fin 34 := ⟨z.val - 11, by omega⟩
              have hez : ez ≠ e := fun h => by
                apply hzv
                exact Fin.ext (by have hv' := congrArg Fin.val h; dsimp [ez, v45] at hv' ⊢; omega)
              have hWz : W z = false := by
                have h1 : restExt W ez = false := by rw [he]; simp [singletonSet, beq_false_of_ne hez]
                have hzEq : (⟨11 + (z.val - 11), by omega⟩ : Fin 45) = z := Fin.ext (by dsimp; omega)
                simpa [restExt, ez, hzEq] using h1
              simp [W', combineCE, hz, allBlue, eraseVertex, beq_false_of_ne hzv, hWz]
      exact CanForce.step hstep ((canForce_G45_ext_empty_iff (restCore W)).mpr hcr)

/-! ### Exact counts for `j = 3, 4, 5` and `j ≥ 6` -/

private theorem zfCoeffWhite_G45_ge_3 {j a b : Nat} (hj3 : 3 ≤ j)
    (ha : HasCard (fun WC : VertexSet 11 => card WC = j ∧ CoreReducible WC) a)
    (hb : HasCard (fun WC : VertexSet 11 => card WC = j - 1 ∧ CoreReducible WC ∧ CoreInNbhd WC) b) :
    zfCoeffWhite G45 j = a + b * 34 := by
  apply countSets_eq
  have hExt0 : HasCard (fun W : VertexSet 45 =>
      card W = j ∧ card (restExt W) = 0 ∧ CoreReducible (restCore W)) a := by
    refine HasCard.ofBijection restCore (fun WC => combineCE WC (allBlue 34)) ?_ ?_ ?_ ?_ ha
    · intro W ⟨_, h0, _⟩
      rw [← (card_eq_zero_iff _).mp h0, combineCE_rest]
    · intro WC _; exact restCore_combineCE WC (allBlue 34)
    · intro W ⟨hcW, h0, hcr⟩
      rw [card_eq_card_core_add_ext, h0] at hcW
      exact ⟨by omega, hcr⟩
    · intro WC ⟨hcC, hcr⟩
      rw [card_eq_card_core_add_ext, restCore_combineCE, restExt_combineCE, card_allBlue]
      exact ⟨by omega, rfl, hcr⟩
  have hFin34 : HasCard (fun _ : Fin 34 => True) 34 :=
    ⟨id, fun _ _ h => h, fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => trivial⟩⟩
  have hProd := HasCard.prod hb hFin34
  let findExt : VertexSet 45 → Fin 34 := fun W =>
    match (List.finRange 34).find? (restExt W) with
    | some e => e
    | none => ⟨0, by omega⟩
  have hfind34 : ∀ e : Fin 34, (List.finRange 34).find? (singletonSet e) = some e := by
    intro e; revert e; decide
  have hExt1 : HasCard (fun W : VertexSet 45 =>
      card W = j ∧ card (restExt W) = 1 ∧ CoreReducible (restCore W) ∧ CoreInNbhd (restCore W)) (b * 34) := by
    refine HasCard.ofBijection (fun W => (restCore W, findExt W))
      (fun p => combineCE p.1 (singletonSet p.2)) ?_ ?_ ?_ ?_ hProd
    · intro W ⟨_, h1, _, _⟩
      rcases eq_singleton_of_card_one h1 with ⟨e, he⟩
      simp only [findExt, he, hfind34 e]
      rw [← he, combineCE_rest]
    · intro ⟨WC, e⟩ _
      simp only [findExt, restCore_combineCE, restExt_combineCE, hfind34 e]
    · intro W ⟨hcW, h1, hcr, hnb⟩
      rw [card_eq_card_core_add_ext, h1] at hcW
      dsimp only
      exact ⟨⟨by omega, hcr, hnb⟩, trivial⟩
    · intro ⟨WC, e⟩ ⟨⟨hcC, hcr, hnb⟩, _⟩
      rw [card_eq_card_core_add_ext, restCore_combineCE, restExt_combineCE, card_singletonSet]
      exact ⟨by omega, rfl, hcr, hnb⟩
  refine HasCard.disjointUnion ?_ ?_ hExt0 hExt1
  · intro W
    constructor
    · rintro ⟨hcW, hcf⟩
      have h := (canForce_G45_ge_3_iff (by omega)).mp hcf
      rcases h with ⟨h0, hcr⟩ | ⟨h1, hcr, hnb⟩
      · exact Or.inl ⟨hcW, h0, hcr⟩
      · exact Or.inr ⟨hcW, h1, hcr, hnb⟩
    · intro h
      rcases h with ⟨hcW, h0, hcr⟩ | ⟨hcW, h1, hcr, hnb⟩
      · exact ⟨hcW, (canForce_G45_ge_3_iff (by omega)).mpr (Or.inl ⟨h0, hcr⟩)⟩
      · exact ⟨hcW, (canForce_G45_ge_3_iff (by omega)).mpr (Or.inr ⟨h1, hcr, hnb⟩)⟩
  · intro W ⟨⟨_, h0, _⟩, ⟨_, h1, _, _⟩⟩
    omega

theorem zfCoeffWhite_G45_3 : zfCoeffWhite G45 3 = 974 := by
  have := zfCoeffWhite_G45_ge_3 (j := 3) (by omega) core_a3 core_b2
  omega

theorem zfCoeffWhite_G45_4 : zfCoeffWhite G45 4 = 989 := by
  have := zfCoeffWhite_G45_ge_3 (j := 4) (by omega) core_a4 core_b3
  omega

theorem zfCoeffWhite_G45_5 : zfCoeffWhite G45 5 = 314 := by
  have := zfCoeffWhite_G45_ge_3 (j := 5) (by omega) core_a5 core_b4
  omega

theorem zfCoeffWhite_G45_ge_6 {j : Nat} (hj : 6 ≤ j) : zfCoeffWhite G45 j = 0 := by
  apply countSets_eq
  apply HasCard.empty
  intro W ⟨hcW, hcf⟩
  exact not_CanForce_of_card_gt H45 (by rw [H45_maxDeg]; omega) hcf

/-! ### Main Theorems -/

/-- Exact zero forcing polynomial of `G45 = H45.compl` and proof that it is non-unimodal. -/
theorem witness45_exact_poly :
    H45.maxDeg = 4 ∧
    zfPolyCoeff G45 45 = 1 ∧
    zfPolyCoeff G45 44 = 45 ∧
    zfPolyCoeff G45 43 = 979 ∧
    zfPolyCoeff G45 42 = 974 ∧
    zfPolyCoeff G45 41 = 989 ∧
    zfPolyCoeff G45 40 = 314 ∧
    (∀ k : Nat, k < 40 → zfPolyCoeff G45 k = 0) ∧
    ¬ Unimodal (zfPoly G45) := by
  have hz45 : zfPolyCoeff G45 45 = 1 := by
    rw [zfPolyCoeff_eq_zfCoeffWhite G45 (by omega)]; exact zfCoeffWhite_G45_0
  have hz44 : zfPolyCoeff G45 44 = 45 := by
    rw [zfPolyCoeff_eq_zfCoeffWhite G45 (by omega)]; exact zfCoeffWhite_G45_1
  have hz43 : zfPolyCoeff G45 43 = 979 := by
    rw [zfPolyCoeff_eq_zfCoeffWhite G45 (by omega)]; exact zfCoeffWhite_G45_2
  have hz42 : zfPolyCoeff G45 42 = 974 := by
    rw [zfPolyCoeff_eq_zfCoeffWhite G45 (by omega)]; exact zfCoeffWhite_G45_3
  have hz41 : zfPolyCoeff G45 41 = 989 := by
    rw [zfPolyCoeff_eq_zfCoeffWhite G45 (by omega)]; exact zfCoeffWhite_G45_4
  have hz40 : zfPolyCoeff G45 40 = 314 := by
    rw [zfPolyCoeff_eq_zfCoeffWhite G45 (by omega)]; exact zfCoeffWhite_G45_5
  have hzlt : ∀ k : Nat, k < 40 → zfPolyCoeff G45 k = 0 := by
    intro k hk
    rw [zfPolyCoeff_eq_zfCoeffWhite G45 (by omega)]
    exact zfCoeffWhite_G45_ge_6 (by omega)
  have hnonuni : ¬ Unimodal (zfPoly G45) := by
    apply not_unimodal_of_valley
      (i := ⟨41, by omega⟩) (j := ⟨42, by omega⟩) (k := ⟨43, by omega⟩)
    · decide
    · decide
    · simp only [zfPoly, hz41, hz42]; omega
    · simp only [zfPoly, hz42, hz43]; omega
  exact ⟨H45_maxDeg, hz45, hz44, hz43, hz42, hz41, hz40, hzlt, hnonuni⟩

/-- Upper bound theorem `f(4) ≤ 45`:
there exists a 45-vertex simple graph `H` with `Δ(H) = 4` whose complement `G = H̄`
has a non-unimodal zero forcing polynomial. -/
theorem exists_non_unimodal_maxDeg4_45 :
    ∃ H : SimpleGraph 45, H.maxDeg = 4 ∧ ¬ Unimodal (zfPoly H.compl) :=
  ⟨H45, witness45_exact_poly.1, witness45_exact_poly.2.2.2.2.2.2.2.2⟩

end ZF4
