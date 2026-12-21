import ZF4.Basic

/-!
# The 11-Vertex Bipartite Core `D`

Constructs the 11-vertex bipartite core `D` from the 6-vertex tree `T` with edges
`{8,9}, {6,7}, {5,9}, {7,8}, {0,9}` on `X = {0,5,6,7,8,9}` and `Y = {1,2,3,4,10}`,
completely characterizes `CoreReducible` and `CoreInNbhd` on `D`, and computes
the exact parameters:
- `a_2 = 55, a_3 = 158, a_4 = 139, a_5 = 42`
- `b_2 = 24, b_3 = 25, b_4 = 8`
-/

namespace ZF4

/-- Partition of `Fin 11` into `X = {0,5,6,7,8,9}` (left, `Fin 6`) and
`Y = {1,2,3,4,10}` (right, `Fin 5`). -/
def splitCore (u : Fin 11) : Fin 6 ⊕ Fin 5 :=
  match u.val with
  | 0 => .inl ⟨0, by omega⟩
  | 1 => .inr ⟨0, by omega⟩
  | 2 => .inr ⟨1, by omega⟩
  | 3 => .inr ⟨2, by omega⟩
  | 4 => .inr ⟨3, by omega⟩
  | 5 => .inl ⟨1, by omega⟩
  | 6 => .inl ⟨2, by omega⟩
  | 7 => .inl ⟨3, by omega⟩
  | 8 => .inl ⟨4, by omega⟩
  | 9 => .inl ⟨5, by omega⟩
  | _ => .inr ⟨4, by omega⟩

/-- Inverse of `splitCore`. -/
def joinCore : Fin 6 ⊕ Fin 5 → Fin 11
  | .inl x =>
    match x.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨5, by omega⟩
    | 2 => ⟨6, by omega⟩
    | 3 => ⟨7, by omega⟩
    | 4 => ⟨8, by omega⟩
    | _ => ⟨9, by omega⟩
  | .inr y =>
    match y.val with
    | 0 => ⟨1, by omega⟩
    | 1 => ⟨2, by omega⟩
    | 2 => ⟨3, by omega⟩
    | 3 => ⟨4, by omega⟩
    | _ => ⟨10, by omega⟩

theorem joinCore_splitCore (u : Fin 11) : joinCore (splitCore u) = u := by
  revert u; decide

theorem splitCore_joinCore (s : Fin 6 ⊕ Fin 5) : splitCore (joinCore s) = s := by
  cases s with
  | inl x => revert x; decide
  | inr y => revert y; decide

/-- Non-incidence adjacency between `X` (`Fin 6`) and `Y` (`Fin 5`):
tree edges on `X = [0,5,6,7,8,9]` are `(4,5), (2,3), (1,5), (3,4), (0,5)`. -/
def bipAdj (x : Fin 6) (y : Fin 5) : Bool :=
  match y.val with
  | 0 => x.val != 4 && x.val != 5
  | 1 => x.val != 2 && x.val != 3
  | 2 => x.val != 1 && x.val != 5
  | 3 => x.val != 3 && x.val != 4
  | _ => x.val != 0 && x.val != 5

/-- The 11-vertex bipartite core graph `D`. -/
def coreH : SimpleGraph 11 where
  adj u v :=
    match splitCore u, splitCore v with
    | .inl x, .inr y => bipAdj x y
    | .inr y, .inl x => bipAdj x y
    | _, _ => false
  symm u v := by
    cases splitCore u <;> cases splitCore v <;> rfl
  loopless u := by
    cases splitCore u <;> rfl

theorem coreH_maxDeg : coreH.maxDeg = 4 := by decide

/-- Restrict a vertex set on `Fin 11` to side `X` (`Fin 6`). -/
def restX (W : VertexSet 11) : VertexSet 6 := fun x => W (joinCore (.inl x))

/-- Restrict a vertex set on `Fin 11` to side `Y` (`Fin 5`). -/
def restY (W : VertexSet 11) : VertexSet 5 := fun y => W (joinCore (.inr y))

/-- Combine side sets on `X` and `Y` into a vertex set on `Fin 11`. -/
def combineXY (WX : VertexSet 6) (WY : VertexSet 5) : VertexSet 11 :=
  fun u => match splitCore u with
    | .inl x => WX x
    | .inr y => WY y

theorem combineXY_rest (W : VertexSet 11) : combineXY (restX W) (restY W) = W := by
  funext u
  unfold combineXY restX restY
  cases h : splitCore u with
  | inl x =>
    dsimp only
    have hj : joinCore (.inl x) = u := by rw [← h, joinCore_splitCore]
    rw [hj]
  | inr y =>
    dsimp only
    have hj : joinCore (.inr y) = u := by rw [← h, joinCore_splitCore]
    rw [hj]

theorem restX_combineXY (WX : VertexSet 6) (WY : VertexSet 5) :
    restX (combineXY WX WY) = WX := by
  funext x
  simp [restX, combineXY, splitCore_joinCore]

theorem restY_combineXY (WX : VertexSet 6) (WY : VertexSet 5) :
    restY (combineXY WX WY) = WY := by
  funext y
  simp [restY, combineXY, splitCore_joinCore]

/-- Bitmask conversions for `Fin 6` (masks in `Fin 64`) and `Fin 5` (masks in `Fin 32`). -/
def maskToSet6 (m : Fin 64) : VertexSet 6 := fun i => m.val.testBit i.val
def maskToSet5 (m : Fin 32) : VertexSet 5 := fun i => m.val.testBit i.val

private def boolsToMask6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 64 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide⟩

private def boolsToMask5 (b0 b1 b2 b3 b4 : Bool) : Fin 32 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide⟩

def setToMask6 (S : VertexSet 6) : Fin 64 :=
  boolsToMask6 (S 0) (S 1) (S 2) (S 3) (S 4) (S 5)

def setToMask5 (S : VertexSet 5) : Fin 32 :=
  boolsToMask5 (S 0) (S 1) (S 2) (S 3) (S 4)

theorem setToMask6_maskToSet6 (m : Fin 64) : setToMask6 (maskToSet6 m) = m := by
  revert m; decide

private theorem maskToSet6_bools (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    maskToSet6 (boolsToMask6 b0 b1 b2 b3 b4 b5) i =
      match i.val with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by
  revert b0 b1 b2 b3 b4 b5 i; decide

theorem maskToSet6_setToMask6 (S : VertexSet 6) : maskToSet6 (setToMask6 S) = S := by
  funext i
  rw [setToMask6, maskToSet6_bools]
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl

theorem setToMask5_maskToSet5 (m : Fin 32) : setToMask5 (maskToSet5 m) = m := by
  revert m; decide

private theorem maskToSet5_bools (b0 b1 b2 b3 b4 : Bool) (i : Fin 5) :
    maskToSet5 (boolsToMask5 b0 b1 b2 b3 b4) i =
      match i.val with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4 := by
  revert b0 b1 b2 b3 b4 i; decide

theorem maskToSet5_setToMask5 (S : VertexSet 5) : maskToSet5 (setToMask5 S) = S := by
  funext i
  rw [setToMask5, maskToSet5_bools]
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl

/-- Cardinality of a set on `Fin 11` equals the sum of its `X`-part and `Y`-part cardinalities. -/
theorem card_eq_card_restX_add_restY (W : VertexSet 11) :
    card W = card (restX W) + card (restY W) := by
  -- Expand explicitly on the 11 vertices; each side contributes 1 iff true.
  change (List.finRange 11).countP W =
    (List.finRange 6).countP (fun x => W (joinCore (.inl x))) +
    (List.finRange 5).countP (fun y => W (joinCore (.inr y)))
  -- Unfold `finRange 11`, `finRange 6`, `finRange 5` directly.
  have h11 : List.finRange 11 =
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩,
       ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩,
       ⟨10, by omega⟩] := by decide
  have h6 : List.finRange 6 =
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩,
       ⟨5, by omega⟩] := by decide
  have h5 : List.finRange 5 =
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] := by decide
  rw [h11, h6, h5]
  simp only [List.countP_cons, List.countP_nil, joinCore]
  omega

/-- A white set `W` in the 11-vertex core is `CoreReducible` if it can be reduced
to at most 1 white vertex using zero forcing steps inside `coreH.compl`. -/
inductive CoreReducible : VertexSet 11 → Prop
  | base {W : VertexSet 11} : card W ≤ 1 → CoreReducible W
  | step {W W' : VertexSet 11} : ForceStep coreH.compl W W' → CoreReducible W' → CoreReducible W

/-- A white set `W` in the core lies in an open neighborhood of `coreH`. -/
def CoreInNbhd (W : VertexSet 11) : Prop :=
  ∃ u : Fin 11, ∀ x : Fin 11, W x = true → coreH.adj u x = true

/-- Helper predicates on sides `X` and `Y`. -/
def isCenterY (y : Fin 5) (WX : VertexSet 6) : Bool :=
  (List.finRange 6).all (fun x => !WX x || bipAdj x y)

def isCenterX (x : Fin 6) (WY : VertexSet 5) : Bool :=
  (List.finRange 5).all (fun y => !WY y || bipAdj x y)

theorem isCenterY_true_iff (y : Fin 5) (WX : VertexSet 6) :
    isCenterY y WX = true ↔ ∀ x : Fin 6, WX x = true → bipAdj x y = true := by
  simp only [isCenterY, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h x hx
    cases h x with
    | inl hf => rw [hx] at hf; contradiction
    | inr ht => exact ht
  · intro h x
    cases hx : WX x
    · exact Or.inl rfl
    · exact Or.inr (h x hx)

theorem isCenterX_true_iff (x : Fin 6) (WY : VertexSet 5) :
    isCenterX x WY = true ↔ ∀ y : Fin 5, WY y = true → bipAdj x y = true := by
  simp only [isCenterX, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h y hy
    cases h y with
    | inl hf => rw [hy] at hf; contradiction
    | inr ht => exact ht
  · intro h y
    cases hy : WY y
    · exact Or.inl rfl
    · exact Or.inr (h y hy)

/-- Every subset of `X` of size `2..5` has a forcing step inside `coreH.compl`
using a `Y`-vertex, shrinking its size by 1 while remaining inside `X`. -/
private theorem exists_step_mask6 (m : Fin 64)
    (h2 : 2 ≤ card (maskToSet6 m)) (h5 : card (maskToSet6 m) ≤ 5) :
    ∃ (y : Fin 5) (x : Fin 6),
      maskToSet6 m x = true ∧
      bipAdj x y = false ∧
      ∀ x' : Fin 6, maskToSet6 m x' = true → x' ≠ x → bipAdj x' y = true := by
  revert m h2 h5; decide

private theorem exists_step_mask5 (m : Fin 32)
    (h2 : 2 ≤ card (maskToSet5 m)) (h5 : card (maskToSet5 m) ≤ 5) :
    ∃ (x : Fin 6) (y : Fin 5),
      maskToSet5 m y = true ∧
      bipAdj x y = false ∧
      ∀ y' : Fin 5, maskToSet5 m y' = true → y' ≠ y → bipAdj x y' = true := by
  revert m h2 h5; decide

private theorem exists_distinguish_XY (x : Fin 6) (y : Fin 5) :
    ∃ x' : Fin 6, x' ≠ x ∧ bipAdj x' y = true := by
  revert x y; decide

/-- Every subset of `X` of size `≤ 5` is `CoreReducible`. -/
theorem coreReducible_on_X : ∀ (k : Nat) (WX : VertexSet 6),
    card WX = k → k ≤ 5 → CoreReducible (combineXY WX (allBlue 5))
  | 0, WX, hk, _ => by
    apply CoreReducible.base
    rw [card_eq_card_restX_add_restY, restX_combineXY, restY_combineXY, hk, card_allBlue]
    omega
  | 1, WX, hk, _ => by
    apply CoreReducible.base
    rw [card_eq_card_restX_add_restY, restX_combineXY, restY_combineXY, hk, card_allBlue]
    omega
  | k + 2, WX, hk, hle => by
    have hm := maskToSet6_setToMask6 WX
    have hcardm : card (maskToSet6 (setToMask6 WX)) = k + 2 := by rw [hm, hk]
    rcases exists_step_mask6 (setToMask6 WX) (by omega) (by omega) with ⟨y, x, hx, hnot, hall⟩
    rw [hm] at hx hall
    let W := combineXY WX (allBlue 5)
    let W' := combineXY (eraseVertex WX x) (allBlue 5)
    have hstep : ForceStep coreH.compl W W' := by
      refine ⟨joinCore (.inr y), joinCore (.inl x), ?_, ?_, ?_, ?_, ?_⟩
      · simp [W, combineXY, splitCore_joinCore, allBlue]
      · simp [W, combineXY, splitCore_joinCore, hx]
      · rw [SimpleGraph.compl_adj_true_iff]
        refine ⟨?_, ?_⟩
        · intro heq
          have := congrArg splitCore heq
          simp [splitCore_joinCore] at this
        · simp [coreH, splitCore_joinCore, hnot]
      · intro w hG hWw
        cases hs : splitCore w with
        | inr y' =>
          exfalso
          simp [W, combineXY, hs, allBlue] at hWw
        | inl x' =>
          have hw : w = joinCore (.inl x') := by rw [← hs, joinCore_splitCore]
          rw [hw]
          by_cases hxx' : x' = x
          · rw [hxx']
          · exfalso
            have hWX' : WX x' = true := by simpa [W, combineXY, hs] using hWw
            have hbip : bipAdj x' y = true := hall x' hWX' hxx'
            have hHfalse : coreH.adj (joinCore (.inr y)) (joinCore (.inl x')) = false := by
              rw [← hw]; exact (SimpleGraph.compl_adj_true_iff coreH).mp hG |>.2
            simp [coreH, splitCore_joinCore, hbip] at hHfalse
      · funext z
        simp only [W', W, eraseVertex, combineXY]
        cases hs : splitCore z with
        | inr y' =>
          have hne : z ≠ joinCore (.inl x) := by
            intro heq; subst heq; simp [splitCore_joinCore] at hs
          simp [beq_false_of_ne hne, allBlue]
        | inl x' =>
          by_cases hxx' : x' = x
          · subst hxx'
            have hz : z = joinCore (.inl x') := by rw [← hs, joinCore_splitCore]
            simp [hz]
          · have hz : z ≠ joinCore (.inl x) := by
              intro heq; subst heq; simp [splitCore_joinCore] at hs; exact hxx' hs.symm
            simp [beq_false_of_ne hz, beq_false_of_ne hxx']
    have hcard' : card (eraseVertex WX x) = k + 1 := by
      have := countP_eraseVertex WX x hx
      omega
    exact CoreReducible.step hstep (coreReducible_on_X (k + 1) (eraseVertex WX x) hcard' (by omega))

/-- Every subset of `Y` of size `≤ 5` is `CoreReducible`. -/
theorem coreReducible_on_Y : ∀ (k : Nat) (WY : VertexSet 5),
    card WY = k → k ≤ 5 → CoreReducible (combineXY (allBlue 6) WY)
  | 0, WY, hk, _ => by
    apply CoreReducible.base
    rw [card_eq_card_restX_add_restY, restX_combineXY, restY_combineXY, hk, card_allBlue]
    omega
  | 1, WY, hk, _ => by
    apply CoreReducible.base
    rw [card_eq_card_restX_add_restY, restX_combineXY, restY_combineXY, hk, card_allBlue]
    omega
  | k + 2, WY, hk, hle => by
    have hm := maskToSet5_setToMask5 WY
    have hcardm : card (maskToSet5 (setToMask5 WY)) = k + 2 := by rw [hm, hk]
    rcases exists_step_mask5 (setToMask5 WY) (by omega) (by omega) with ⟨x, y, hy, hnot, hall⟩
    rw [hm] at hy hall
    let W := combineXY (allBlue 6) WY
    let W' := combineXY (allBlue 6) (eraseVertex WY y)
    have hstep : ForceStep coreH.compl W W' := by
      refine ⟨joinCore (.inl x), joinCore (.inr y), ?_, ?_, ?_, ?_, ?_⟩
      · simp [W, combineXY, splitCore_joinCore, allBlue]
      · simp [W, combineXY, splitCore_joinCore, hy]
      · rw [SimpleGraph.compl_adj_true_iff]
        refine ⟨?_, ?_⟩
        · intro heq
          have := congrArg splitCore heq
          simp [splitCore_joinCore] at this
        · simp [coreH, splitCore_joinCore, hnot]
      · intro w hG hWw
        cases hs : splitCore w with
        | inl x' =>
          exfalso
          simp [W, combineXY, hs, allBlue] at hWw
        | inr y' =>
          have hw : w = joinCore (.inr y') := by rw [← hs, joinCore_splitCore]
          rw [hw]
          by_cases hyy' : y' = y
          · rw [hyy']
          · exfalso
            have hWY' : WY y' = true := by simpa [W, combineXY, hs] using hWw
            have hbip : bipAdj x y' = true := hall y' hWY' hyy'
            have hHfalse : coreH.adj (joinCore (.inl x)) (joinCore (.inr y')) = false := by
              rw [← hw]; exact (SimpleGraph.compl_adj_true_iff coreH).mp hG |>.2
            simp [coreH, splitCore_joinCore, hbip] at hHfalse
      · funext z
        simp only [W', W, eraseVertex, combineXY]
        cases hs : splitCore z with
        | inl x' =>
          have hne : z ≠ joinCore (.inr y) := by
            intro heq; subst heq; simp [splitCore_joinCore] at hs
          simp [beq_false_of_ne hne, allBlue]
        | inr y' =>
          by_cases hyy' : y' = y
          · subst hyy'
            have hz : z = joinCore (.inr y') := by rw [← hs, joinCore_splitCore]
            simp [hz]
          · have hz : z ≠ joinCore (.inr y) := by
              intro heq; subst heq; simp [splitCore_joinCore] at hs; exact hyy' hs.symm
            simp [beq_false_of_ne hz, beq_false_of_ne hyy']
    have hcard' : card (eraseVertex WY y) = k + 1 := by
      have := countP_eraseVertex WY y hy
      omega
    exact CoreReducible.step hstep (coreReducible_on_Y (k + 1) (eraseVertex WY y) hcard' (by omega))

/-- Every cross-side pair `{x, y}` is `CoreReducible`. -/
theorem coreReducible_cross_pair (x : Fin 6) (y : Fin 5) :
    CoreReducible (combineXY (singletonSet x) (singletonSet y)) := by
  rcases exists_distinguish_XY x y with ⟨x', hx'x, hbip⟩
  let W := combineXY (singletonSet x) (singletonSet y)
  let W' := combineXY (allBlue 6) (singletonSet y)
  have hstep : ForceStep coreH.compl W W' := by
    refine ⟨joinCore (.inl x'), joinCore (.inl x), ?_, ?_, ?_, ?_, ?_⟩
    · simp [W, combineXY, splitCore_joinCore, singletonSet, beq_false_of_ne hx'x]
    · simp [W, combineXY, splitCore_joinCore, singletonSet]
    · rw [SimpleGraph.compl_adj_true_iff]
      refine ⟨?_, ?_⟩
      · intro heq
        have := congrArg splitCore heq
        simp [splitCore_joinCore] at this
        exact hx'x this
      · simp [coreH, splitCore_joinCore]
    · intro w hG hWw
      cases hs : splitCore w with
      | inl x'' =>
        have h1 : x'' = x := by simpa [W, combineXY, hs, singletonSet] using hWw
        subst h1
        rw [← hs, joinCore_splitCore]
      | inr y'' =>
        exfalso
        have h1 : y'' = y := by simpa [W, combineXY, hs, singletonSet] using hWw
        subst h1
        have hw : w = joinCore (.inr y'') := by rw [← hs, joinCore_splitCore]
        have hHfalse : coreH.adj (joinCore (.inl x')) w = false :=
          (SimpleGraph.compl_adj_true_iff coreH).mp hG |>.2
        rw [hw] at hHfalse
        simp [coreH, splitCore_joinCore, hbip] at hHfalse
    · funext z
      simp only [W', W, eraseVertex, combineXY]
      cases hs : splitCore z with
      | inl x'' =>
        by_cases hxx : x'' = x
        · subst hxx
          have hz : z = joinCore (.inl x'') := by rw [← hs, joinCore_splitCore]
          simp [hz, allBlue]
        · have hz : z ≠ joinCore (.inl x) := by
            intro heq; subst heq; simp [splitCore_joinCore] at hs; exact hxx hs.symm
          simp [beq_false_of_ne hz, singletonSet, beq_false_of_ne hxx, allBlue]
      | inr y'' =>
        have hz : z ≠ joinCore (.inl x) := by
          intro heq; subst heq; simp [splitCore_joinCore] at hs
        simp [beq_false_of_ne hz]
  refine CoreReducible.step hstep (CoreReducible.base ?_)
  rw [card_eq_card_restX_add_restY, restX_combineXY, restY_combineXY, card_allBlue, card_singletonSet]
  omega

/-- Helper: if `card S = 1`, `S = singletonSet a` for a unique `a`. -/
theorem eq_singleton_of_card_one {n : Nat} {S : VertexSet n} (h1 : card S = 1) :
    ∃ a : Fin n, S = singletonSet a := by
  have hpos : 0 < (List.finRange n).countP S := by unfold card at h1; omega
  rcases List.countP_pos_iff.mp hpos with ⟨a, _, ha⟩
  refine ⟨a, ?_⟩
  have h0 : card (eraseVertex S a) = 0 := by
    have := countP_eraseVertex S a ha
    omega
  have hall := (card_eq_zero_iff _).mp h0
  funext x
  by_cases hxa : x = a
  · subst hxa; simp [singletonSet, ha]
  · have hfx : eraseVertex S a x = false := by rw [hall]; rfl
    simp [eraseVertex, singletonSet, beq_false_of_ne hxa] at hfx ⊢
    exact hfx

/-- Helper: if `card S ≥ 2`, `S` contains two distinct elements. -/
theorem exists_two_of_card_ge_two {n : Nat} {S : VertexSet n} (h2 : 2 ≤ card S) :
    ∃ a b : Fin n, a ≠ b ∧ S a = true ∧ S b = true := by
  have hpos1 : 0 < (List.finRange n).countP S := by unfold card at h2; omega
  rcases List.countP_pos_iff.mp hpos1 with ⟨a, _, ha⟩
  have hcard' : card (eraseVertex S a) + 1 = card S := countP_eraseVertex S a ha
  have hpos2 : 0 < (List.finRange n).countP (eraseVertex S a) := by
    unfold card at hcard' h2; omega
  rcases List.countP_pos_iff.mp hpos2 with ⟨b, _, hb⟩
  have hab : a ≠ b := by
    intro heq; subst heq; simp [eraseVertex] at hb
  have hb' : S b = true := by
    simpa [eraseVertex, beq_false_of_ne (Ne.symm hab)] using hb
  exact ⟨a, b, hab, ha, hb'⟩

/-- In a bipartite graph, no vertex can force when both sides have `≥ 2` white vertices. -/
theorem not_coreReducible_both_ge_two {W : VertexSet 11}
    (hX : 2 ≤ card (restX W)) (hY : 2 ≤ card (restY W)) : ¬ CoreReducible W := by
  intro hcr
  cases hcr with
  | base hle =>
    rw [card_eq_card_restX_add_restY] at hle
    omega
  | step hstep _ =>
    rcases hstep with ⟨u, v, hu, hv, _, huniq, _⟩
    rcases exists_two_of_card_ge_two hX with ⟨x₁, x₂, hxne, hx₁, hx₂⟩
    rcases exists_two_of_card_ge_two hY with ⟨y₁, y₂, hyne, hy₁, hy₂⟩
    have hsub : ∀ z : Fin 11, W z = true → z ≠ v → coreH.adj u z = true := by
      intro z hWz hzv
      cases hadj : coreH.compl.adj u z
      · rcases (SimpleGraph.compl_adj_false_iff coreH).mp hadj with rfl | hH
        · rw [hu] at hWz; contradiction
        · exact hH
      · exact absurd (huniq z hadj hWz) hzv
    cases hsu : splitCore u with
    | inl xu =>
      -- u ∈ X has no neighbors in X, yet at least one of x₁, x₂ is ≠ v
      have hne1 : joinCore (.inl x₁) ≠ joinCore (.inl x₂) := fun heq => by
        have := congrArg splitCore heq
        simp [splitCore_joinCore] at this
        exact hxne this
      by_cases hv1 : joinCore (.inl x₁) = v
      · have hv2 : joinCore (.inl x₂) ≠ v := fun heq => hne1 (hv1.trans heq.symm)
        have hH := hsub (joinCore (.inl x₂)) hx₂ hv2
        simp [coreH, hsu, splitCore_joinCore] at hH
      · have hH := hsub (joinCore (.inl x₁)) hx₁ hv1
        simp [coreH, hsu, splitCore_joinCore] at hH
    | inr yu =>
      have hne1 : joinCore (.inr y₁) ≠ joinCore (.inr y₂) := fun heq => by
        have := congrArg splitCore heq
        simp [splitCore_joinCore] at this
        exact hyne this
      by_cases hv1 : joinCore (.inr y₁) = v
      · have hv2 : joinCore (.inr y₂) ≠ v := fun heq => hne1 (hv1.trans heq.symm)
        have hH := hsub (joinCore (.inr y₂)) hy₂ hv2
        simp [coreH, hsu, splitCore_joinCore] at hH
      · have hH := hsub (joinCore (.inr y₁)) hy₁ hv1
        simp [coreH, hsu, splitCore_joinCore] at hH

/-- Exact characterization when `|W_X| ≥ 2` and `W_Y = {y}` (`|W_X| ≤ 4`):
`CoreReducible` iff `W_X` has a center in `Y \ {y}`. -/
theorem coreReducible_X_plus_one {WX : VertexSet 6} {y : Fin 5}
    (h2 : 2 ≤ card WX) (h4 : card WX ≤ 4) :
    CoreReducible (combineXY WX (singletonSet y)) ↔
      ∃ u : Fin 5, u ≠ y ∧ isCenterY u WX = true := by
  let W := combineXY WX (singletonSet y)
  constructor
  · intro hcr
    cases hcr with
    | base hle =>
      rw [card_eq_card_restX_add_restY, restX_combineXY, restY_combineXY, card_singletonSet] at hle
      omega
    | step hstep _ =>
      rcases hstep with ⟨u, v, hu, hv, _, huniq, _⟩
      have hsub : ∀ z : Fin 11, W z = true → z ≠ v → coreH.adj u z = true := by
        intro z hWz hzv
        cases hadj : coreH.compl.adj u z
        · rcases (SimpleGraph.compl_adj_false_iff coreH).mp hadj with rfl | hH
          · dsimp only [W] at hWz; rw [hu] at hWz; contradiction
          · exact hH
        · exact absurd (huniq z hadj hWz) hzv
      rcases exists_two_of_card_ge_two h2 with ⟨x₁, x₂, hxne, hx₁, hx₂⟩
      cases hsu : splitCore u with
      | inl xu =>
        exfalso
        have hne1 : joinCore (.inl x₁) ≠ joinCore (.inl x₂) := fun heq => by
          have := congrArg splitCore heq
          simp [splitCore_joinCore] at this
          exact hxne this
        by_cases hv1 : joinCore (.inl x₁) = v
        · have hv2 : joinCore (.inl x₂) ≠ v := fun heq => hne1 (hv1.trans heq.symm)
          have hH := hsub (joinCore (.inl x₂)) (by simpa [W, combineXY, splitCore_joinCore] using hx₂) hv2
          simp [coreH, hsu, splitCore_joinCore] at hH
        · have hH := hsub (joinCore (.inl x₁)) (by simpa [W, combineXY, splitCore_joinCore] using hx₁) hv1
          simp [coreH, hsu, splitCore_joinCore] at hH
      | inr yu =>
        -- Since u ∈ Y, u has no neighbors in Y, so v MUST be joinCore (.inr y)!
        have hv_eq : v = joinCore (.inr y) := by
          apply Classical.byContradiction
          intro hne
          have hWy : W (joinCore (.inr y)) = true := by
            simp [W, combineXY, splitCore_joinCore, singletonSet]
          have hH := hsub (joinCore (.inr y)) hWy (Ne.symm hne)
          simp [coreH, hsu, splitCore_joinCore] at hH
        have huy : yu ≠ y := by
          intro heq; subst heq
          have hu_eq : u = joinCore (.inr yu) := by rw [← hsu, joinCore_splitCore]
          rw [hu_eq] at hu
          simp [combineXY, splitCore_joinCore, singletonSet] at hu
        refine ⟨yu, huy, (isCenterY_true_iff yu WX).mpr ?_⟩
        intro x hWx
        have hzx : joinCore (.inl x) ≠ v := by
          rw [hv_eq]
          intro heq
          have := congrArg splitCore heq
          simp [splitCore_joinCore] at this
        have hH := hsub (joinCore (.inl x)) (by simpa [W, combineXY, splitCore_joinCore] using hWx) hzx
        simpa [coreH, hsu, splitCore_joinCore] using hH
  · rintro ⟨u, huy, hcent⟩
    have hall := (isCenterY_true_iff u WX).mp hcent
    let W' := combineXY WX (allBlue 5)
    have hstep : ForceStep coreH.compl W W' := by
      refine ⟨joinCore (.inr u), joinCore (.inr y), ?_, ?_, ?_, ?_, ?_⟩
      · simp [W, combineXY, splitCore_joinCore, singletonSet, beq_false_of_ne huy]
      · simp [W, combineXY, splitCore_joinCore, singletonSet]
      · rw [SimpleGraph.compl_adj_true_iff]
        refine ⟨?_, ?_⟩
        · intro heq
          have := congrArg splitCore heq
          simp [splitCore_joinCore] at this
          exact huy this
        · simp [coreH, splitCore_joinCore]
      · intro w hG hWw
        cases hs : splitCore w with
        | inr y' =>
          have h1 : y' = y := by simpa [W, combineXY, hs, singletonSet] using hWw
          subst h1; rw [← hs, joinCore_splitCore]
        | inl x' =>
          exfalso
          have hWx' : WX x' = true := by simpa [W, combineXY, hs] using hWw
          have hw : w = joinCore (.inl x') := by rw [← hs, joinCore_splitCore]
          have hHfalse : coreH.adj (joinCore (.inr u)) w = false :=
            (SimpleGraph.compl_adj_true_iff coreH).mp hG |>.2
          rw [hw] at hHfalse
          have hbip := hall x' hWx'
          simp [coreH, splitCore_joinCore, hbip] at hHfalse
      · funext z
        simp only [W', W, eraseVertex, combineXY]
        cases hs : splitCore z with
        | inl x' =>
          have hz : z ≠ joinCore (.inr y) := by
            intro heq; subst heq; simp [splitCore_joinCore] at hs
          simp [beq_false_of_ne hz]
        | inr y' =>
          by_cases hyy : y' = y
          · subst hyy
            have hz : z = joinCore (.inr y') := by rw [← hs, joinCore_splitCore]
            simp [hz, allBlue]
          · have hz : z ≠ joinCore (.inr y) := by
              intro heq; subst heq; simp [splitCore_joinCore] at hs; exact hyy hs.symm
            simp [beq_false_of_ne hz, singletonSet, beq_false_of_ne hyy, allBlue]
    exact CoreReducible.step hstep (coreReducible_on_X (card WX) WX rfl (by omega))

/-- Symmetric exact characterization when `|W_Y| ≥ 2` and `W_X = {x}` (`|W_Y| ≤ 4`):
`CoreReducible` iff `W_Y` has a center in `X \ {x}`. -/
theorem coreReducible_Y_plus_one {WY : VertexSet 5} {x : Fin 6}
    (h2 : 2 ≤ card WY) (h4 : card WY ≤ 4) :
    CoreReducible (combineXY (singletonSet x) WY) ↔
      ∃ u : Fin 6, u ≠ x ∧ isCenterX u WY = true := by
  let W := combineXY (singletonSet x) WY
  constructor
  · intro hcr
    cases hcr with
    | base hle =>
      rw [card_eq_card_restX_add_restY, restX_combineXY, restY_combineXY, card_singletonSet] at hle
      omega
    | step hstep _ =>
      rcases hstep with ⟨u, v, hu, hv, _, huniq, _⟩
      have hsub : ∀ z : Fin 11, W z = true → z ≠ v → coreH.adj u z = true := by
        intro z hWz hzv
        cases hadj : coreH.compl.adj u z
        · rcases (SimpleGraph.compl_adj_false_iff coreH).mp hadj with rfl | hH
          · dsimp only [W] at hWz; rw [hu] at hWz; contradiction
          · exact hH
        · exact absurd (huniq z hadj hWz) hzv
      rcases exists_two_of_card_ge_two h2 with ⟨y₁, y₂, hyne, hy₁, hy₂⟩
      cases hsu : splitCore u with
      | inr yu =>
        exfalso
        have hne1 : joinCore (.inr y₁) ≠ joinCore (.inr y₂) := fun heq => by
          have := congrArg splitCore heq
          simp [splitCore_joinCore] at this
          exact hyne this
        by_cases hv1 : joinCore (.inr y₁) = v
        · have hv2 : joinCore (.inr y₂) ≠ v := fun heq => hne1 (hv1.trans heq.symm)
          have hH := hsub (joinCore (.inr y₂)) (by simpa [W, combineXY, splitCore_joinCore] using hy₂) hv2
          simp [coreH, hsu, splitCore_joinCore] at hH
        · have hH := hsub (joinCore (.inr y₁)) (by simpa [W, combineXY, splitCore_joinCore] using hy₁) hv1
          simp [coreH, hsu, splitCore_joinCore] at hH
      | inl xu =>
        have hv_eq : v = joinCore (.inl x) := by
          apply Classical.byContradiction
          intro hne
          have hWx : W (joinCore (.inl x)) = true := by
            simp [W, combineXY, splitCore_joinCore, singletonSet]
          have hH := hsub (joinCore (.inl x)) hWx (Ne.symm hne)
          simp [coreH, hsu, splitCore_joinCore] at hH
        have hux : xu ≠ x := by
          intro heq; subst heq
          have hu_eq : u = joinCore (.inl xu) := by rw [← hsu, joinCore_splitCore]
          rw [hu_eq] at hu
          simp [combineXY, splitCore_joinCore, singletonSet] at hu
        refine ⟨xu, hux, (isCenterX_true_iff xu WY).mpr ?_⟩
        intro y hWy
        have hzy : joinCore (.inr y) ≠ v := by
          rw [hv_eq]
          intro heq
          have := congrArg splitCore heq
          simp [splitCore_joinCore] at this
        have hH := hsub (joinCore (.inr y)) (by simpa [W, combineXY, splitCore_joinCore] using hWy) hzy
        simpa [coreH, hsu, splitCore_joinCore] using hH
  · rintro ⟨u, hux, hcent⟩
    have hall := (isCenterX_true_iff u WY).mp hcent
    let W' := combineXY (allBlue 6) WY
    have hstep : ForceStep coreH.compl W W' := by
      refine ⟨joinCore (.inl u), joinCore (.inl x), ?_, ?_, ?_, ?_, ?_⟩
      · simp [W, combineXY, splitCore_joinCore, singletonSet, beq_false_of_ne hux]
      · simp [W, combineXY, splitCore_joinCore, singletonSet]
      · rw [SimpleGraph.compl_adj_true_iff]
        refine ⟨?_, ?_⟩
        · intro heq
          have := congrArg splitCore heq
          simp [splitCore_joinCore] at this
          exact hux this
        · simp [coreH, splitCore_joinCore]
      · intro w hG hWw
        cases hs : splitCore w with
        | inl x' =>
          have h1 : x' = x := by simpa [W, combineXY, hs, singletonSet] using hWw
          subst h1; rw [← hs, joinCore_splitCore]
        | inr y' =>
          exfalso
          have hWy' : WY y' = true := by simpa [W, combineXY, hs] using hWw
          have hw : w = joinCore (.inr y') := by rw [← hs, joinCore_splitCore]
          have hHfalse : coreH.adj (joinCore (.inl u)) w = false :=
            (SimpleGraph.compl_adj_true_iff coreH).mp hG |>.2
          rw [hw] at hHfalse
          have hbip := hall y' hWy'
          simp [coreH, splitCore_joinCore, hbip] at hHfalse
      · funext z
        simp only [W', W, eraseVertex, combineXY]
        cases hs : splitCore z with
        | inr y' =>
          have hz : z ≠ joinCore (.inl x) := by
            intro heq; subst heq; simp [splitCore_joinCore] at hs
          simp [beq_false_of_ne hz]
        | inl x' =>
          by_cases hxx : x' = x
          · subst hxx
            have hz : z = joinCore (.inl x') := by rw [← hs, joinCore_splitCore]
            simp [hz, allBlue]
          · have hz : z ≠ joinCore (.inl x) := by
              intro heq; subst heq; simp [splitCore_joinCore] at hs; exact hxx hs.symm
            simp [beq_false_of_ne hz, singletonSet, beq_false_of_ne hxx, allBlue]
    exact CoreReducible.step hstep (coreReducible_on_Y (card WY) WY rfl (by omega))

/-- Exact characterization of `CoreInNbhd`: a set in a bipartite graph
lies in an open neighborhood iff it is contained on one side and has a center on the other. -/
theorem coreInNbhd_iff {W : VertexSet 11} :
    CoreInNbhd W ↔
      (card (restY W) = 0 ∧ ∃ y : Fin 5, isCenterY y (restX W) = true) ∨
      (card (restX W) = 0 ∧ ∃ x : Fin 6, isCenterX x (restY W) = true) := by
  constructor
  · rintro ⟨u, hu⟩
    cases hsu : splitCore u with
    | inr yu =>
      left
      refine ⟨?_, yu, (isCenterY_true_iff yu (restX W)).mpr ?_⟩
      · rw [card_eq_zero_iff]
        funext y
        cases hy : restY W y
        · rfl
        · exfalso
          have hH := hu (joinCore (.inr y)) hy
          simp [coreH, hsu, splitCore_joinCore] at hH
      · intro x hx
        have hH := hu (joinCore (.inl x)) hx
        simpa [coreH, hsu, splitCore_joinCore] using hH
    | inl xu =>
      right
      refine ⟨?_, xu, (isCenterX_true_iff xu (restY W)).mpr ?_⟩
      · rw [card_eq_zero_iff]
        funext x
        cases hx : restX W x
        · rfl
        · exfalso
          have hH := hu (joinCore (.inl x)) hx
          simp [coreH, hsu, splitCore_joinCore] at hH
      · intro y hy
        have hH := hu (joinCore (.inr y)) hy
        simpa [coreH, hsu, splitCore_joinCore] using hH
  · intro h
    rcases h with ⟨hY0, y, hy⟩ | ⟨hX0, x, hx⟩
    · refine ⟨joinCore (.inr y), ?_⟩
      intro z hWz
      have hall := (isCenterY_true_iff y (restX W)).mp hy
      cases hsz : splitCore z with
      | inr y' =>
        exfalso
        have hY := (card_eq_zero_iff _).mp hY0
        have hz : z = joinCore (.inr y') := by rw [← hsz, joinCore_splitCore]
        have : restY W y' = false := by rw [hY]; rfl
        rw [restY, ← hz, hWz] at this
        contradiction
      | inl x' =>
        have hz : z = joinCore (.inl x') := by rw [← hsz, joinCore_splitCore]
        have hx' : restX W x' = true := by rw [restX, ← hz]; exact hWz
        have hbip := hall x' hx'
        simp [coreH, splitCore_joinCore, hsz, hbip]
    · refine ⟨joinCore (.inl x), ?_⟩
      intro z hWz
      have hall := (isCenterX_true_iff x (restY W)).mp hx
      cases hsz : splitCore z with
      | inl x' =>
        exfalso
        have hX := (card_eq_zero_iff _).mp hX0
        have hz : z = joinCore (.inl x') := by rw [← hsz, joinCore_splitCore]
        have : restX W x' = false := by rw [hX]; rfl
        rw [restX, ← hz, hWz] at this
        contradiction
      | inr y' =>
        have hz : z = joinCore (.inr y') := by rw [← hsz, joinCore_splitCore]
        have hy' : restY W y' = true := by rw [restY, ← hz]; exact hWz
        have hbip := hall y' hy'
        simp [coreH, splitCore_joinCore, hsz, hbip]

/-! ### Exact finite counts on `Fin 64` and `Fin 32` -/

private def hasCenterY (m : Fin 64) : Bool :=
  (List.finRange 5).any (fun y => isCenterY y (maskToSet6 m))

private def hasCenterX (m : Fin 32) : Bool :=
  (List.finRange 6).any (fun x => isCenterX x (maskToSet5 m))

private def hasOtherCenterY (m : Fin 64) (y : Fin 5) : Bool :=
  (List.finRange 5).any (fun u => (u != y) && isCenterY u (maskToSet6 m))

private def hasOtherCenterX (m : Fin 32) (x : Fin 6) : Bool :=
  (List.finRange 6).any (fun u => (u != x) && isCenterX u (maskToSet5 m))

private def allPairs64x5 : List (Fin 64 × Fin 5) :=
  (List.finRange 64).flatMap (fun m => (List.finRange 5).map (fun y => (m, y)))

private def allPairs32x6 : List (Fin 32 × Fin 6) :=
  (List.finRange 32).flatMap (fun m => (List.finRange 6).map (fun x => (m, x)))

private theorem nodup_filter_finRange (n : Nat) (p : Fin n → Bool) :
    ((List.finRange n).filter p).Nodup :=
  (List.nodup_finRange n).filter p

private theorem nodup_allPairs64x5 : allPairs64x5.Nodup :=
  nodup_flatMap_pair (List.finRange 64) (fun _ => List.finRange 5)
    (List.nodup_finRange 64) (fun _ => List.nodup_finRange 5)

private theorem nodup_allPairs32x6 : allPairs32x6.Nodup :=
  nodup_flatMap_pair (List.finRange 32) (fun _ => List.finRange 6)
    (List.nodup_finRange 32) (fun _ => List.nodup_finRange 6)

private theorem mem_allPairs64x5 (p : Fin 64 × Fin 5) : p ∈ allPairs64x5 := by
  unfold allPairs64x5
  rw [List.mem_flatMap]
  exact ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

private theorem mem_allPairs32x6 (p : Fin 32 × Fin 6) : p ∈ allPairs32x6 := by
  unfold allPairs32x6
  rw [List.mem_flatMap]
  exact ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

/-- Helper: build `HasCard` on `VertexSet 11` for sets on `X` (`card restY = 0`)
satisfying a decidable predicate on `Fin 64`. -/
private theorem hasCard_onX (p : Fin 64 → Bool) (k : Nat)
    (hlen : ((List.finRange 64).filter p).length = k) :
    HasCard (fun W : VertexSet 11 => card (restY W) = 0 ∧ p (setToMask6 (restX W)) = true) k := by
  have hL : HasCard (fun m : Fin 64 => p m = true) k := by
    rw [← hlen]
    apply HasCard.ofNodupList _ (nodup_filter_finRange 64 p)
    intro m; simp [List.mem_finRange]
  refine HasCard.ofBijection (fun W => setToMask6 (restX W))
    (fun m => combineXY (maskToSet6 m) (allBlue 5)) ?_ ?_ ?_ ?_ hL
  · intro W ⟨hY0, _⟩
    rw [maskToSet6_setToMask6, ← (card_eq_zero_iff _).mp hY0, combineXY_rest]
  · intro m _; rw [restX_combineXY, setToMask6_maskToSet6]
  · intro W ⟨_, hp⟩; exact hp
  · intro m hp
    rw [restX_combineXY, restY_combineXY, card_allBlue, setToMask6_maskToSet6]
    exact ⟨rfl, hp⟩

/-- Helper: build `HasCard` on `VertexSet 11` for sets on `Y` (`card restX = 0`)
satisfying a decidable predicate on `Fin 32`. -/
private theorem hasCard_onY (p : Fin 32 → Bool) (k : Nat)
    (hlen : ((List.finRange 32).filter p).length = k) :
    HasCard (fun W : VertexSet 11 => card (restX W) = 0 ∧ p (setToMask5 (restY W)) = true) k := by
  have hL : HasCard (fun m : Fin 32 => p m = true) k := by
    rw [← hlen]
    apply HasCard.ofNodupList _ (nodup_filter_finRange 32 p)
    intro m; simp [List.mem_finRange]
  refine HasCard.ofBijection (fun W => setToMask5 (restY W))
    (fun m => combineXY (allBlue 6) (maskToSet5 m)) ?_ ?_ ?_ ?_ hL
  · intro W ⟨hX0, _⟩
    rw [maskToSet5_setToMask5, ← (card_eq_zero_iff _).mp hX0, combineXY_rest]
  · intro m _; rw [restY_combineXY, setToMask5_maskToSet5]
  · intro W ⟨_, hp⟩; exact hp
  · intro m hp
    rw [restX_combineXY, restY_combineXY, card_allBlue, setToMask5_maskToSet5]
    exact ⟨rfl, hp⟩

/-- Helper: `HasCard` on `VertexSet 11` for `(W_X, {y})` sets matching `p : Fin 64 × Fin 5 → Bool`. -/
private theorem hasCard_X_plus_one (p : Fin 64 × Fin 5 → Bool) (k : Nat)
    (hlen : (allPairs64x5.filter p).length = k) :
    HasCard (fun W : VertexSet 11 =>
      ∃ y : Fin 5, restY W = singletonSet y ∧ p (setToMask6 (restX W), y) = true) k := by
  have hL : HasCard (fun q : Fin 64 × Fin 5 => p q = true) k := by
    rw [← hlen]
    apply HasCard.ofNodupList _ (nodup_allPairs64x5.filter p)
    intro q; simp [mem_allPairs64x5]
  let toP : VertexSet 11 → Fin 64 × Fin 5 := fun W =>
    (setToMask6 (restX W),
      match (List.finRange 5).find? (fun y => restY W y) with
      | some y => y
      | none => ⟨0, by omega⟩)
  let fromP : Fin 64 × Fin 5 → VertexSet 11 := fun q =>
    combineXY (maskToSet6 q.1) (singletonSet q.2)
  have hfind : ∀ y : Fin 5,
      (List.finRange 5).find? (fun z => singletonSet y z) = some y := by
    intro y; revert y; decide
  refine HasCard.ofBijection toP fromP ?_ ?_ ?_ ?_ hL
  · intro W ⟨y, hY, _⟩
    simp only [toP, fromP, hY, hfind y, maskToSet6_setToMask6]
    rw [← hY, combineXY_rest]
  · intro ⟨m, y⟩ _
    simp only [toP, fromP, restX_combineXY, restY_combineXY, setToMask6_maskToSet6, hfind y]
  · intro W ⟨y, hY, hp⟩
    simpa [toP, hY, hfind y] using hp
  · intro ⟨m, y⟩ hp
    refine ⟨y, ?_, ?_⟩
    · simp [fromP, restY_combineXY]
    · simpa [fromP, restX_combineXY, setToMask6_maskToSet6] using hp

/-- Helper: `HasCard` on `VertexSet 11` for `({x}, W_Y)` sets matching `p : Fin 32 × Fin 6 → Bool`. -/
private theorem hasCard_Y_plus_one (p : Fin 32 × Fin 6 → Bool) (k : Nat)
    (hlen : (allPairs32x6.filter p).length = k) :
    HasCard (fun W : VertexSet 11 =>
      ∃ x : Fin 6, restX W = singletonSet x ∧ p (setToMask5 (restY W), x) = true) k := by
  have hL : HasCard (fun q : Fin 32 × Fin 6 => p q = true) k := by
    rw [← hlen]
    apply HasCard.ofNodupList _ (nodup_allPairs32x6.filter p)
    intro q; simp [mem_allPairs32x6]
  let toP : VertexSet 11 → Fin 32 × Fin 6 := fun W =>
    (setToMask5 (restY W),
      match (List.finRange 6).find? (fun x => restX W x) with
      | some x => x
      | none => ⟨0, by omega⟩)
  let fromP : Fin 32 × Fin 6 → VertexSet 11 := fun q =>
    combineXY (singletonSet q.2) (maskToSet5 q.1)
  have hfind : ∀ x : Fin 6,
      (List.finRange 6).find? (fun z => singletonSet x z) = some x := by
    intro x; revert x; decide
  refine HasCard.ofBijection toP fromP ?_ ?_ ?_ ?_ hL
  · intro W ⟨x, hX, _⟩
    simp only [toP, fromP, hX, hfind x, maskToSet5_setToMask5]
    rw [← hX, combineXY_rest]
  · intro ⟨m, x⟩ _
    simp only [toP, fromP, restX_combineXY, restY_combineXY, setToMask5_maskToSet5, hfind x]
  · intro W ⟨x, hX, hp⟩
    simpa [toP, hX, hfind x] using hp
  · intro ⟨m, x⟩ hp
    refine ⟨x, ?_, ?_⟩
    · simp [fromP, restX_combineXY]
    · simpa [fromP, restY_combineXY, setToMask5_maskToSet5] using hp

/-- Exact `b_j` (`j = 2, 3, 4`): `b_2 = 24, b_3 = 25, b_4 = 8`. -/
private theorem hasCard_core_b_general (j : Nat) (hj2 : 2 ≤ j) (hj4 : j ≤ 4)
    (kX kY : Nat)
    (hX : ((List.finRange 64).filter (fun m => (card (maskToSet6 m) == j) && hasCenterY m)).length = kX)
    (hY : ((List.finRange 32).filter (fun m => (card (maskToSet5 m) == j) && hasCenterX m)).length = kY) :
    HasCard (fun W : VertexSet 11 => card W = j ∧ CoreReducible W ∧ CoreInNbhd W) (kX + kY) := by
  have hPX := hasCard_onX (fun m => (card (maskToSet6 m) == j) && hasCenterY m) kX hX
  have hPY := hasCard_onY (fun m => (card (maskToSet5 m) == j) && hasCenterX m) kY hY
  refine HasCard.disjointUnion ?_ ?_ hPX hPY
  · intro W
    constructor
    · rintro ⟨hc, _, hnb⟩
      rcases coreInNbhd_iff.mp hnb with ⟨hY0, y, hy⟩ | ⟨hX0, x, hx⟩
      · left
        refine ⟨hY0, ?_⟩
        have hcX : card (restX W) = j := by rw [card_eq_card_restX_add_restY, hY0] at hc; omega
        simp only [Bool.and_eq_true, beq_iff_eq, maskToSet6_setToMask6, hcX, true_and]
        exact List.any_eq_true.mpr ⟨y, List.mem_finRange y, by simpa [maskToSet6_setToMask6] using hy⟩
      · right
        refine ⟨hX0, ?_⟩
        have hcY : card (restY W) = j := by rw [card_eq_card_restX_add_restY, hX0] at hc; omega
        simp only [Bool.and_eq_true, beq_iff_eq, maskToSet5_setToMask5, hcY, true_and]
        exact List.any_eq_true.mpr ⟨x, List.mem_finRange x, by simpa [maskToSet5_setToMask5] using hx⟩
    · intro h
      rcases h with ⟨hY0, hp⟩ | ⟨hX0, hp⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, maskToSet6_setToMask6] at hp
        rcases hp with ⟨hcX, hcy⟩
        have hcW : card W = j := by rw [card_eq_card_restX_add_restY, hcX, hY0]; omega
        have hcr : CoreReducible W := by
          have hW : W = combineXY (restX W) (allBlue 5) := by
            rw [← (card_eq_zero_iff _).mp hY0, combineXY_rest]
          rw [hW]
          exact coreReducible_on_X j (restX W) hcX (by omega)
        rcases List.any_eq_true.mp hcy with ⟨y, _, hy⟩
        rw [maskToSet6_setToMask6] at hy
        exact ⟨hcW, hcr, coreInNbhd_iff.mpr (Or.inl ⟨hY0, y, hy⟩)⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, maskToSet5_setToMask5] at hp
        rcases hp with ⟨hcY, hcx⟩
        have hcW : card W = j := by rw [card_eq_card_restX_add_restY, hX0, hcY]; omega
        have hcr : CoreReducible W := by
          have hW : W = combineXY (allBlue 6) (restY W) := by
            rw [← (card_eq_zero_iff _).mp hX0, combineXY_rest]
          rw [hW]
          exact coreReducible_on_Y j (restY W) hcY (by omega)
        rcases List.any_eq_true.mp hcx with ⟨x, _, hx⟩
        rw [maskToSet5_setToMask5] at hx
        exact ⟨hcW, hcr, coreInNbhd_iff.mpr (Or.inr ⟨hX0, x, hx⟩)⟩
  · intro W ⟨⟨hY0, hpX⟩, ⟨hX0, _⟩⟩
    simp only [Bool.and_eq_true, beq_iff_eq, maskToSet6_setToMask6] at hpX
    omega

theorem core_b2 : HasCard (fun W : VertexSet 11 => card W = 2 ∧ CoreReducible W ∧ CoreInNbhd W) 24 :=
  hasCard_core_b_general 2 (by omega) (by omega) 14 10 (by decide) (by decide)

theorem core_b3 : HasCard (fun W : VertexSet 11 => card W = 3 ∧ CoreReducible W ∧ CoreInNbhd W) 25 :=
  hasCard_core_b_general 3 (by omega) (by omega) 15 10 (by decide) (by decide)

theorem core_b4 : HasCard (fun W : VertexSet 11 => card W = 4 ∧ CoreReducible W ∧ CoreInNbhd W) 8 :=
  hasCard_core_b_general 4 (by omega) (by omega) 5 3 (by decide) (by decide)

/-- Exact `a_j` (`j = 3, 4, 5`): `a_3 = 158, a_4 = 139, a_5 = 42`. -/
private theorem hasCard_core_a_general (j : Nat) (hj3 : 3 ≤ j) (hj5 : j ≤ 5)
    (kX kY kX1 kY1 : Nat)
    (hX : ((List.finRange 64).filter (fun m => card (maskToSet6 m) == j)).length = kX)
    (hY : ((List.finRange 32).filter (fun m => card (maskToSet5 m) == j)).length = kY)
    (hX1 : (allPairs64x5.filter (fun q => (card (maskToSet6 q.1) == j - 1) && hasOtherCenterY q.1 q.2)).length = kX1)
    (hY1 : (allPairs32x6.filter (fun q => (card (maskToSet5 q.1) == j - 1) && hasOtherCenterX q.1 q.2)).length = kY1) :
    HasCard (fun W : VertexSet 11 => card W = j ∧ CoreReducible W) ((kX + kY) + (kX1 + kY1)) := by
  have cX := hasCard_onX (fun m => card (maskToSet6 m) == j) kX hX
  have cY := hasCard_onY (fun m => card (maskToSet5 m) == j) kY hY
  have cX1 := hasCard_X_plus_one (fun q => (card (maskToSet6 q.1) == j - 1) && hasOtherCenterY q.1 q.2) kX1 hX1
  have cY1 := hasCard_Y_plus_one (fun q => (card (maskToSet5 q.1) == j - 1) && hasOtherCenterX q.1 q.2) kY1 hY1
  have cSame := HasCard.disjointUnion (P := fun W =>
      (card (restY W) = 0 ∧ (card (maskToSet6 (setToMask6 (restX W))) == j) = true) ∨
      (card (restX W) = 0 ∧ (card (maskToSet5 (setToMask5 (restY W))) == j) = true))
    (fun _ => Iff.rfl) (fun W ⟨⟨_, hx⟩, ⟨hx0, _⟩⟩ => by
      simp [maskToSet6_setToMask6] at hx; omega) cX cY
  have cCross := HasCard.disjointUnion (P := fun W =>
      (∃ y : Fin 5, restY W = singletonSet y ∧
        ((card (maskToSet6 (setToMask6 (restX W))) == j - 1) && hasOtherCenterY (setToMask6 (restX W)) y) = true) ∨
      (∃ x : Fin 6, restX W = singletonSet x ∧
        ((card (maskToSet5 (setToMask5 (restY W))) == j - 1) && hasOtherCenterX (setToMask5 (restY W)) x) = true))
    (fun _ => Iff.rfl) (fun W ⟨⟨y, hY, hx⟩, ⟨x, hX, _⟩⟩ => by
      simp only [Bool.and_eq_true, beq_iff_eq, maskToSet6_setToMask6] at hx
      rw [hX, card_singletonSet] at hx; omega) cX1 cY1
  refine HasCard.disjointUnion ?_ ?_ cSame cCross
  · intro W
    constructor
    · rintro ⟨hcW, hcr⟩
      have hsum : card (restX W) + card (restY W) = j := by
        rw [← card_eq_card_restX_add_restY]; exact hcW
      by_cases hY0 : card (restY W) = 0
      · left; left
        refine ⟨hY0, ?_⟩
        simp [maskToSet6_setToMask6]; omega
      · by_cases hX0 : card (restX W) = 0
        · left; right
          refine ⟨hX0, ?_⟩
          simp [maskToSet5_setToMask5]; omega
        · by_cases hY1 : card (restY W) = 1
          · right; left
            rcases eq_singleton_of_card_one hY1 with ⟨y, hy⟩
            have hW : W = combineXY (restX W) (singletonSet y) := by
              rw [← hy, combineXY_rest]
            rw [hW] at hcr
            have ⟨u, huy, hcu⟩ := (coreReducible_X_plus_one (by omega) (by omega)).mp hcr
            refine ⟨y, hy, ?_⟩
            simp only [Bool.and_eq_true, beq_iff_eq, maskToSet6_setToMask6]
            refine ⟨by omega, List.any_eq_true.mpr ⟨u, List.mem_finRange u, ?_⟩⟩
            simp [bne_iff_ne, huy, maskToSet6_setToMask6, hcu]
          · by_cases hX1 : card (restX W) = 1
            · right; right
              rcases eq_singleton_of_card_one hX1 with ⟨x, hx⟩
              have hW : W = combineXY (singletonSet x) (restY W) := by
                rw [← hx, combineXY_rest]
              rw [hW] at hcr
              have ⟨u, hux, hcu⟩ := (coreReducible_Y_plus_one (by omega) (by omega)).mp hcr
              refine ⟨x, hx, ?_⟩
              simp only [Bool.and_eq_true, beq_iff_eq, maskToSet5_setToMask5]
              refine ⟨by omega, List.any_eq_true.mpr ⟨u, List.mem_finRange u, ?_⟩⟩
              simp [bne_iff_ne, hux, maskToSet5_setToMask5, hcu]
            · exfalso
              exact not_coreReducible_both_ge_two (by omega) (by omega) hcr
    · intro h
      rcases h with (⟨hY0, hp⟩ | ⟨hX0, hp⟩) | (⟨y, hy, hp⟩ | ⟨x, hx, hp⟩)
      · simp only [beq_iff_eq, maskToSet6_setToMask6] at hp
        have hW : W = combineXY (restX W) (allBlue 5) := by
          rw [← (card_eq_zero_iff _).mp hY0, combineXY_rest]
        exact ⟨by rw [card_eq_card_restX_add_restY, hp, hY0]; omega,
               by rw [hW]; exact coreReducible_on_X j (restX W) hp hj5⟩
      · simp only [beq_iff_eq, maskToSet5_setToMask5] at hp
        have hW : W = combineXY (allBlue 6) (restY W) := by
          rw [← (card_eq_zero_iff _).mp hX0, combineXY_rest]
        exact ⟨by rw [card_eq_card_restX_add_restY, hX0, hp]; omega,
               by rw [hW]; exact coreReducible_on_Y j (restY W) hp hj5⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, maskToSet6_setToMask6] at hp
        rcases hp with ⟨hcX, hcent⟩
        rcases List.any_eq_true.mp hcent with ⟨u, _, hu⟩
        simp only [Bool.and_eq_true, bne_iff_ne, maskToSet6_setToMask6] at hu
        have hW : W = combineXY (restX W) (singletonSet y) := by rw [← hy, combineXY_rest]
        refine ⟨by rw [card_eq_card_restX_add_restY, hcX, hy, card_singletonSet]; omega, ?_⟩
        rw [hW]
        exact (coreReducible_X_plus_one (by omega) (by omega)).mpr ⟨u, hu.1, hu.2⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, maskToSet5_setToMask5] at hp
        rcases hp with ⟨hcY, hcent⟩
        rcases List.any_eq_true.mp hcent with ⟨u, _, hu⟩
        simp only [Bool.and_eq_true, bne_iff_ne, maskToSet5_setToMask5] at hu
        have hW : W = combineXY (singletonSet x) (restY W) := by rw [← hx, combineXY_rest]
        refine ⟨by rw [card_eq_card_restX_add_restY, hx, card_singletonSet, hcY]; omega, ?_⟩
        rw [hW]
        exact (coreReducible_Y_plus_one (by omega) (by omega)).mpr ⟨u, hu.1, hu.2⟩
  · intro W ⟨hS, hC⟩
    rcases hS with ⟨hY0, _⟩ | ⟨hX0, _⟩ <;> rcases hC with ⟨y, hy, hp⟩ | ⟨x, hx, hp⟩
    · rw [hy, card_singletonSet] at hY0; omega
    · simp only [Bool.and_eq_true, beq_iff_eq, maskToSet5_setToMask5] at hp; omega
    · simp only [Bool.and_eq_true, beq_iff_eq, maskToSet6_setToMask6] at hp; omega
    · rw [hx, card_singletonSet] at hX0; omega

theorem core_a3 : HasCard (fun W : VertexSet 11 => card W = 3 ∧ CoreReducible W) 158 :=
  hasCard_core_a_general 3 (by omega) (by omega) 20 10 68 60
    (by decide) (by decide) (by decide) (by decide)

theorem core_a4 : HasCard (fun W : VertexSet 11 => card W = 4 ∧ CoreReducible W) 139 :=
  hasCard_core_a_general 4 (by omega) (by omega) 15 5 65 54
    (by decide) (by decide) (by decide) (by decide)

theorem core_a5 : HasCard (fun W : VertexSet 11 => card W = 5 ∧ CoreReducible W) 42 :=
  hasCard_core_a_general 5 (by omega) (by omega) 6 1 20 15
    (by decide) (by decide) (by decide) (by decide)

end ZF4
