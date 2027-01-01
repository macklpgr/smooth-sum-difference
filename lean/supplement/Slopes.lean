import Counting

open Finset
namespace Smooth

variable {B : ℕ}

/-- The digit branch of the paper's test, after cancelling the radix. -/
def active (j B : ℕ) (v : ℤ) := v.natAbs < j * B^3

instance (j B : ℕ) (v : ℤ) : Decidable (active j B v) :=
  inferInstanceAs (Decidable (v.natAbs < j * B^3))

theorem active_iff (j : ℕ) (hB : 0 < B) (v : ℤ) :
    active j B v ↔ B * (v.natAbs + 1) ≤ j * B^4 := by
  rw [show j * B^4 = B*(j * B^3) by ring, Nat.mul_le_mul_left_iff hB]
  rfl

/-- Height above the left endpoint in units of the new mesh. The old
right endpoint has offset Bv, also when the digit branch is active. -/
def offset (j : ℕ) (g : Fin B → Fin B) (v : ℤ) (i : ℕ) : ℤ :=
  if active j B v then
    if h : i < B then (g ⟨i,h⟩).val else (i : ℤ)*v
  else (i : ℤ)*v

def child (j : ℕ) (g : Fin B → Fin B) (v : ℤ) (i : Fin B) : ℤ :=
  offset j g v (i.val+1) - offset j g v i.val

theorem endpoints [NeZero B] (j : ℕ) (g : Fin B → Fin B) (hg : g 0 = 0) (v : ℤ) :
    offset j g v 0 = 0 ∧ offset j g v B = (B : ℤ)*v ∧
      ∑ i, child j g v i = (B : ℤ)*v := by
  have left : offset j g v 0 = 0 := by
    have e : (⟨0, NeZero.pos B⟩ : Fin B) = 0 := rfl
    simp [offset, NeZero.pos B, e, hg]
  have right : offset j g v B = (B : ℤ)*v := by simp [offset]
  refine ⟨left, right, ?_⟩
  rw [show ∑ i, child j g v i =
      ∑ i ∈ range B, (offset j g v (i+1) - offset j g v i) from
        Fin.sum_univ_eq_sum_range (fun i => offset j g v (i+1) - offset j g v i) B,
      sum_range_sub, left, right, sub_zero]

theorem linear {j : ℕ} (g : Fin B → Fin B) {v : ℤ}
    (h : ¬active j B v) (i : Fin B) : child j g v i = v := by
  simp only [child, offset, ite_eq_right h, Nat.cast_add, Nat.cast_one]
  ring

/-- Only the last digit may carry a large slope in an active parent. -/
theorem local_bound {j : ℕ} (g : Fin B → Fin B) {v : ℤ}
    (h : active j B v) (i : Fin B) :
    (child j g v i).natAbs ≤ B + if i.val = B-1 then B*v.natAbs else 0 := by
  simp only [child, offset, ite_eq_left h, dite_eq_left i.isLt]
  by_cases e : i.val = B-1
  · have he : i.val+1 = B := by omega
    rw [he, dite_eq_right (lt_irrefl _), ite_eq_left e]
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have := (g i).isLt
    omega
  · have he : i.val+1 < B := by omega
    rw [dite_eq_left he, ite_eq_right e]
    have := (g i).isLt
    have := (g ⟨i.val+1, he⟩).isLt
    omega

theorem slope_bound (j : ℕ) (g : Fin B → Fin B) (v : ℤ) (i : Fin B)
    (hv : v.natAbs ≤ j * B^4) : (child j g v i).natAbs ≤ j * B^4 := by
  by_cases h : active j B v
  · refine (local_bound g h i).trans (le_trans ?_ ((active_iff j
      (Nat.zero_lt_of_lt i.isLt) v).mp h))
    rw [mul_add, mul_one]
    split <;> omega
  · rw [linear g h]
    exact hv

theorem child_mass (j : ℕ) (g : Fin B → Fin B) (v : ℤ) :
    ∑ i, (child j g v i).natAbs ≤ B * (v.natAbs + B) := by
  by_cases h : active j B v
  · refine (sum_le_sum (s := univ) (fun i _ => local_bound g h i)).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun i => if i = B-1 then B*v.natAbs else 0),
      sum_ite_eq']
    rw [mul_add]
    split <;> omega
  · simp only [linear g h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

def high (B : ℕ) (v : ℤ) : ℕ := if B < v.natAbs then 1 else 0

def skipped (j B : ℕ) (v : ℤ) : ℕ := if active j B v then 0 else 1

theorem child_high (j : ℕ) (g : Fin B → Fin B) (v : ℤ) :
    ∑ i, high B (child j g v i) ≤ 1 + B * skipped j B v := by
  by_cases h : active j B v
  · have hu (i : Fin B) : high B (child j g v i) ≤ if i.val = B-1 then 1 else 0 := by
      have := local_bound g h i
      unfold high
      split_ifs at * <;> omega
    refine (sum_le_sum (s := univ) (fun i _ => hu i)).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun i => if i = B-1 then 1 else 0), sum_ite_eq']
    split <;> omega
  · simp only [linear g h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      skipped, ite_eq_right h, mul_one]
    unfold high
    split <;> simp

/-- The uniform finite population at a given level. Each cell has one
descendant for each digit. Heights and slopes use integer mesh units. -/
structure Grid where
  Cell : Type
  cells : Fintype Cell
  slope : Cell → ℤ
  left : Cell → ℤ
  index : Cell → ℕ

attribute [instance] Grid.cells

namespace Grid

def start : Grid := ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, fun _ => 0⟩

def refineGrid (S : Grid) (j : ℕ) (g : Fin B → Fin B) : Grid where
  Cell := S.Cell × Fin B
  cells := inferInstance
  slope z := child j g (S.slope z.1) z.2
  left z := (B : ℤ)*S.left z.1 + offset j g (S.slope z.1) z.2.val
  index z := B*S.index z.1 + z.2.val

def size (S : Grid) := Fintype.card S.Cell
def mass (S : Grid) := ∑ x, (S.slope x).natAbs
def skips (S : Grid) (j B : ℕ) := ∑ x, skipped j B (S.slope x)
def large (S : Grid) (B : ℕ) := ∑ x, high B (S.slope x)

theorem refine_size (S : Grid) (j : ℕ) (g : Fin B → Fin B) :
    (S.refineGrid j g).size = S.size * B := by
  change Fintype.card (S.Cell × Fin B) = _
  rw [Fintype.card_prod, Fintype.card_fin]
  rfl

theorem refine_mass (S : Grid) (j : ℕ) (g : Fin B → Fin B) :
    (S.refineGrid j g).mass ≤ B * (S.mass + S.size * B) := by
  change (∑ z : S.Cell × Fin B, (child j g (S.slope z.1) z.2).natAbs) ≤ _
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (fun x _ => child_mass j g (S.slope x))).trans_eq ?_
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, card_univ]
  rfl

theorem refine_large (S : Grid) (j : ℕ) (g : Fin B → Fin B) :
    (S.refineGrid j g).large B ≤ S.size + B * S.skips j B := by
  change (∑ z : S.Cell × Fin B, high B (child j g (S.slope z.1) z.2)) ≤ _
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (fun x _ => child_high j g (S.slope x))).trans_eq ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, mul_one, ← mul_sum]
  rfl

theorem skip_mass (S : Grid) (j B : ℕ) : j * B^3 * S.skips j B ≤ S.mass := by
  unfold skips mass
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  unfold skipped
  split
  · simp
  · rw [mul_one]; exact le_of_not_gt (by assumption)

end Grid

/-- Step j+1 uses b (j+1). The value b 0 only supplies an initial bound. -/
def grid (b : ℕ → ℕ) (g : ∀ j, Fin (b j) → Fin (b j)) : ℕ → Grid
  | 0 => Grid.start
  | j+1 => (grid b g j).refineGrid (j+1) (g (j+1))

variable {b : ℕ → ℕ} (g : ∀ j, Fin (b j) → Fin (b j))

theorem grid_size (j : ℕ) : (grid b g j).size = ∏ i ∈ range j, b (i+1) := by
  induction j with
  | zero => rw [prod_range_zero]; rfl
  | succ j ih => rw [grid, Grid.refine_size, ih, prod_range_succ]

theorem grid_bound (hb : Monotone b) (j : ℕ) :
    ∀ x, ((grid b g j).slope x).natAbs ≤ j * (b j)^4 := by
  induction j with
  | zero => simp [grid, Grid.start]
  | succ j ih =>
    rw [grid]
    rintro ⟨x,i⟩
    exact slope_bound (j+1) (g (j+1)) _ i
      ((ih x).trans (Nat.mul_le_mul (Nat.le_succ j)
        (Nat.pow_le_pow_left (hb (Nat.le_succ j)) 4)))

theorem grid_mass (hb : Monotone b) (j : ℕ) :
    (grid b g j).mass ≤ j * b j * (grid b g j).size := by
  induction j with
  | zero => simp [grid, Grid.start, Grid.mass]
  | succ j ih =>
    rw [grid, Grid.refine_size]
    have hm := ih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left j (hb (Nat.le_succ j))))
    refine (Grid.refine_mass _ _ _).trans ?_
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm _)).trans_eq (by ring)

/-- At most a 1/B² fraction of parents require linear subdivision. -/
theorem rare_linear (hb : Monotone b) (hpos : ∀ j, 0 < b j) (j : ℕ) :
    b (j+1)^2 * (grid b g j).skips (j+1) (b (j+1)) ≤ (grid b g j).size := by
  let R := b (j+1)
  let S := grid b g j
  have hm : S.mass ≤ (j+1)*R*S.size :=
    (grid_mass g hb j).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.le_succ j) (hb (Nat.le_succ j))))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos j) (hpos (j+1)))
  exact le_trans (le_of_eq (by dsimp [R,S]; ring)) ((S.skip_mass (j+1) R).trans hm)

/-- In particular, a uniformly chosen cell has probability at most
1/B + 1/B² of slope magnitude greater than the current radix. -/
theorem rare_large (hb : Monotone b) (hpos : ∀ j, 0 < b j) (j : ℕ) :
    b (j+1)^2 * (grid b g (j+1)).large (b (j+1)) ≤
      (b (j+1) + 1) * (grid b g (j+1)).size := by
  rw [grid, Grid.refine_size]
  refine (Nat.mul_le_mul_left _ (Grid.refine_large _ _ _)).trans ?_
  have h := Nat.mul_le_mul_left (b (j+1)) (rare_linear g hb hpos j)
  linarith only [h]

#print axioms endpoints
#print axioms grid_bound
#print axioms grid_mass
#print axioms rare_linear
#print axioms rare_large

end Smooth
