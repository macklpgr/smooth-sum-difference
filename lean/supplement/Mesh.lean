import Slopes

open Finset
namespace Smooth

variable {b : ℕ → ℕ} (g : ∀ j, Fin (b j) → Fin (b j))

/-- The path population enumerates the mesh indices once each. -/
theorem grid_index (hpos : ∀ j, 0 < b (j+1)) (j : ℕ) :
    let S := grid b g j
    univ.image S.index = range S.size ∧ Function.Injective S.index := by
  have cov (k : ℕ) : range (grid b g k).size ⊆ univ.image (grid b g k).index := by
    induction k with
    | zero =>
      intro n hn
      have h : n < 1 := mem_range.mp hn
      exact mem_image.mpr ⟨(), mem_univ _, show 0 = n by omega⟩
    | succ k ih =>
      intro n hn
      rw [grid, Grid.refine_size, mem_range] at hn
      have hd := (Nat.div_lt_iff_lt_mul (hpos k)).mpr hn
      obtain ⟨x, _, he⟩ := mem_image.mp (ih (mem_range.mpr hd))
      refine mem_image.mpr ⟨(x, ⟨n % b (k+1), Nat.mod_lt n (hpos k)⟩), mem_univ _, ?_⟩
      change b (k+1) * (grid b g k).index x + n % b (k+1) = n
      rw [he, Nat.div_add_mod]
  have eq := eq_of_subset_of_card_le (cov j)
    (card_image_le.trans (by rw [card_range, card_univ]; exact le_rfl))
  refine ⟨eq.symm, ?_⟩
  have h : Set.InjOn (grid b g j).index (↑(univ : Finset (grid b g j).Cell)) := by
    rw [← card_image_iff, ← eq, card_range, card_univ]
    rfl
  exact fun _ _ he => h (mem_univ _) (mem_univ _) he

/-- Heights in units of 1/P_j. Only indices through P_j are used. -/
def node : ℕ → ℕ → ℤ
  | 0, _ => 0
  | j+1, n =>
    let k := n / b (j+1)
    let v := node j (k+1) - node j k
    (b (j+1) : ℤ)*node j k + offset (j+1) (g (j+1)) v (n % b (j+1))

variable [∀ j, NeZero (b j)] (hg : ∀ j, g (j+1) 0 = 0)

include hg

theorem preserve (j k : ℕ) :
    node g (j+1) (b (j+1)*k) = (b (j+1) : ℤ) * node g j k := by
  rw [node, Nat.mul_div_cancel_left _ (NeZero.pos _), Nat.mul_mod_right]
  dsimp only
  rw [(endpoints _ _ (hg j) _).1, add_zero]

theorem within_cell (j k i : ℕ) (hi : i ≤ b (j+1)) :
    node g (j+1) (b (j+1)*k+i) = (b (j+1) : ℤ) * node g j k +
      offset (j+1) (g (j+1)) (node g j (k+1) - node g j k) i := by
  rcases hi.eq_or_lt with rfl | h
  · rw [← Nat.mul_succ, preserve g hg, (endpoints _ _ (hg j) _).2.1]
    ring
  · rw [node, Nat.mul_add_div (NeZero.pos _), Nat.div_eq_of_lt h, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h]

theorem boundary (j : ℕ) :
    node g j 0 = 0 ∧ node g j (grid b g j).size = 0 := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    constructor
    · simpa [ih.1] using preserve g hg j 0
    · rw [grid, Grid.refine_size, Nat.mul_comm, preserve g hg, ih.2, mul_zero]

/-- Every cell reads its two heights from a single array of grid values.
In particular its right height agrees with the next cell's left height. -/
theorem grid_nodes (j : ℕ) :
    ∀ x : (grid b g j).Cell,
      (grid b g j).left x = node g j ((grid b g j).index x) ∧
      (grid b g j).slope x = node g j ((grid b g j).index x + 1) -
        node g j ((grid b g j).index x) := by
  induction j with
  | zero => intro x; simp [grid, Grid.start, node]
  | succ j ih =>
    rintro ⟨x,i⟩
    simp only [grid, Grid.refineGrid, child, (ih x).1, (ih x).2]
    rw [Nat.add_assoc, within_cell g hg j _ _ i.isLt.le,
      within_cell g hg j _ _ i.isLt]
    exact ⟨rfl, by ring⟩

/-- Deviation from the old linear interpolant at every new vertex, in
units of the finer mesh. Dividing by P_(j+1) gives (1+M_j)/P_j. -/
theorem vertex_error (hb : Monotone b) (j k i : ℕ)
    (hk : k < (grid b g j).size) (hi : i ≤ b (j+1)) :
    (node g (j+1) (b (j+1)*k+i) -
      ((b (j+1) : ℤ) * node g j k + (i : ℤ) * (node g j (k+1) - node g j k))).natAbs ≤
      b (j+1) * (1+j*(b j)^4) := by
  have hm := mem_range.mpr hk
  rw [← (grid_index g (fun _ => NeZero.pos _) j).1] at hm
  obtain ⟨x, _, he⟩ := mem_image.mp hm
  have hv := grid_bound g hb j x
  rw [(grid_nodes g hg j x).2, he] at hv
  rw [within_cell g hg j k i hi, add_sub_add_left_eq_sub]
  unfold offset
  split
  · split
    · refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, mul_add, mul_one]
      exact Nat.add_le_add (Fin.isLt _).le (Nat.mul_le_mul hi hv)
    · simp
  · simp

#print axioms grid_index
#print axioms preserve
#print axioms boundary
#print axioms grid_nodes
#print axioms vertex_error

end Smooth
