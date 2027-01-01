import Mesh
import Mathlib.Order.LiminfLimsup

open Filter Finset
noncomputable section
namespace Smooth

structure Scheme where
  b : ℕ → ℕ
  big : ∀ i, 3 ≤ b i
  mono : Monotone b
  g : ∀ j, Fin (b j) → Fin (b j)
  zero : ∀ j, (g j ⟨0, by have := big j; omega⟩).val = 0

namespace Scheme

variable (s : Scheme)

instance (j : ℕ) : NeZero (s.b j) := ⟨by have := s.big j; omega⟩

theorem gz (j : ℕ) : s.g (j+1) 0 = 0 := Fin.ext (s.zero _)

def P (j : ℕ) : ℝ := (grid s.b s.g j).size
def V (j k : ℕ) : ℝ := node s.g j k / s.P j
def cap (j : ℕ) : ℝ := (j : ℝ) * s.b j ^ 4

@[simp] theorem start : s.P 0 = 1 := by simp [P, grid_size]
theorem step (j : ℕ) : s.P (j+1) = s.P j * s.b (j+1) := by
  unfold P
  rw [grid, Grid.refine_size, Nat.cast_mul]

theorem three (j : ℕ) : (3 : ℝ) ≤ s.b j := by exact_mod_cast s.big j

theorem grows (j : ℕ) : (2 : ℝ)^j ≤ s.P j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, step]
    exact mul_le_mul ih (by linarith [s.three (j+1)]) (by norm_num) ((by positivity : (0:ℝ) ≤ 2^j).trans ih)

theorem pos (j : ℕ) : 0 < s.P j := lt_of_lt_of_le (by positivity) (s.grows j)

theorem cap_nn (j : ℕ) : 0 ≤ s.cap j := by unfold cap; positivity

theorem adjacent (j k : ℕ) (hk : k < (grid s.b s.g j).size) :
    |s.V j (k+1) - s.V j k| ≤ s.cap j / s.P j := by
  have hm := mem_range.mpr hk
  rw [← (grid_index s.g (fun _ => NeZero.pos _) j).1] at hm
  obtain ⟨x, _, he⟩ := mem_image.mp hm
  have hv := grid_bound s.g s.mono j x
  rw [(grid_nodes s.g s.gz j x).2, he] at hv
  rw [V, V, ← sub_div, abs_div, abs_of_pos (s.pos _)]
  apply div_le_div_of_nonneg_right _ (s.pos j).le
  rw [← Int.cast_sub, ← Int.cast_abs]
  unfold cap
  have hi := Int.ofNat_le.mpr hv
  rw [Int.natCast_natAbs] at hi
  exact_mod_cast hi

theorem refine_bound (j k i : ℕ) (hi : i ≤ s.b (j+1)) (z R : ℝ)
    (h : |s.V j k - z| ≤ R) (h' : |s.V j (k+1) - z| ≤ R) :
    |s.V (j+1) (s.b (j+1)*k+i) - z| ≤ R + 1 / s.P j := by
  have hp := s.pos j
  have hb : (0 : ℝ) < s.b (j+1) := by linarith [s.three (j+1)]
  have hlin : |((s.b (j+1) : ℝ) - i) * (s.V j k - z) +
      i * (s.V j (k+1) - z)| ≤ s.b (j+1) * R := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i)]
    exact (add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (Nat.cast_le.mpr hi)))
      (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _))).trans_eq (by ring)
  rw [V, step, within_cell s.g s.gz j k i hi]
  have linear_case :
      |(((s.b (j+1) : ℤ) * node s.g j k + (i : ℤ) *
        (node s.g j (k+1) - node s.g j k) : ℤ) : ℝ) /
          (s.P j * s.b (j+1)) - z| ≤ R + 1 / s.P j := by
    refine le_trans (b := R) ?_ (le_add_of_nonneg_right (by positivity))
    rw [← mul_le_mul_iff_right₀ hb, ← abs_of_pos hb, ← abs_mul, abs_of_pos hb]
    refine le_trans (le_of_eq (congrArg abs ?_)) hlin
    unfold V
    push_cast
    field_simp
    ring
  unfold offset
  split
  · split
    · rename_i hi'
      let a := (s.g (j+1) ⟨i,hi'⟩).val
      have ha : (a : ℝ) ≤ s.b (j+1) := Nat.cast_le.mpr (Fin.isLt _).le
      push_cast
      rw [show ((s.b (j+1) : ℝ) * node s.g j k + (a : ℝ)) / (s.P j * s.b (j+1)) - z =
          s.V j k - z + (a : ℝ) / (s.P j * s.b (j+1)) by unfold V; field_simp; ring]
      refine (abs_add_le _ _).trans (add_le_add h ?_)
      rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hp]
      nlinarith
    · exact linear_case
  · exact linear_case

def idx (j : ℕ) (x : ℝ) := ⌊s.P j * x⌋₊
def approx (j : ℕ) (x : ℝ) := s.V j (s.idx j x)
def F (x : ℝ) := limsup (fun j => s.approx j x) atTop

theorem nest (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∃ i < s.b (j+1), s.idx (j+1) x = s.b (j+1)*s.idx j x + i := by
  unfold idx
  rw [step, mul_comm (s.P j), mul_assoc]
  have hp := mul_nonneg (s.pos j).le hx
  have hb : (0 : ℝ) < s.b (j+1) := by linarith [s.three (j+1)]
  have lo : s.b (j+1) * ⌊s.P j*x⌋₊ ≤ ⌊(s.b (j+1) : ℝ) * (s.P j*x)⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hp) hb.le
  have hi : ⌊(s.b (j+1) : ℝ) * (s.P j*x)⌋₊ < s.b (j+1) * ⌊s.P j*x⌋₊ + s.b (j+1) := by
    rw [Nat.floor_lt (mul_nonneg hb.le hp)]
    push_cast
    simpa only [mul_add, mul_one] using mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (s.P j*x)) hb
  exact ⟨_ - s.b (j+1)*⌊s.P j*x⌋₊, by omega, (Nat.add_sub_of_le lo).symm⟩

theorem trap (j : ℕ) {x : ℝ} (hx : 0 ≤ x) (z R : ℝ)
    (h : |s.approx j x - z| ≤ R) (h' : |s.V j (s.idx j x+1) - z| ≤ R) :
    |s.F x - z| ≤ R + 2 / s.P j := by
  let A := R + 2 / s.P j
  have aux (n : ℕ) (hn : j ≤ n) :
      |s.approx n x - z| ≤ A - 2 / s.P n ∧
      |s.V n (s.idx n x+1) - z| ≤ A - 2 / s.P n := by
    induction n, hn using Nat.le_induction with
    | base => simpa only [A, add_sub_cancel_right] using And.intro h h'
    | succ n _ ih =>
      obtain ⟨i,hi,he⟩ := s.nest n hx
      have key : 2 / s.P (n+1) ≤ 1 / s.P n := by
        rw [step, div_le_div_iff₀ (s.pos (n+1) |>.trans_eq (s.step n)) (s.pos n)]
        nlinarith [s.pos n, s.three (n+1)]
      have H := fun i hi => (s.refine_bound n (s.idx n x) i hi z _ ih.1 ih.2).trans
        (show A - 2 / s.P n + 1 / s.P n ≤ A - 2 / s.P (n+1) by simp only [div_eq_mul_inv] at key ⊢; linarith)
      rw [approx, he, Nat.add_assoc]
      exact ⟨H i hi.le, H (i+1) hi⟩
  have ev : ∀ᶠ n in atTop, z - A ≤ s.approx n x ∧ s.approx n x ≤ z + A := by
    filter_upwards [eventually_ge_atTop j] with n hn
    have := abs_le.mp ((aux n hn).1.trans (sub_le_self _ (div_nonneg (by norm_num) (s.pos _).le)))
    constructor <;> linarith
  have lo := ev.mono fun _ h => h.1
  have hi := ev.mono fun _ h => h.2
  have up : s.F x ≤ z + A := limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ lo) hi
  have low : z - A ≤ s.F x := by
    apply le_limsup_of_le (isBoundedUnder_of_eventually_le hi)
    intro b hb
    obtain ⟨n,hn,hn'⟩ := (lo.and hb).exists
    exact hn.trans hn'
  change |s.F x - z| ≤ A
  rw [abs_le]
  constructor <;> linarith

theorem ends : s.F 0 = 0 ∧ s.F 1 = 0 := by
  have a (j : ℕ) : s.approx j 0 = 0 := by
    simp [approx, V, idx, (boundary s.g s.gz j).1]
  have b (j : ℕ) : s.approx j 1 = 0 := by
    simp [approx, V, idx, P, (boundary s.g s.gz j).2]
  simp [F, a, b]

theorem close (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |s.F x - s.approx j x| ≤ (s.cap j + 2) / s.P j := by
  have hp := s.pos j
  have hc := s.cap_nn j
  rcases hx.2.eq_or_lt with rfl | hl
  · simp [s.ends.2, approx, V, idx, P, (boundary s.g s.gz j).2]
    exact div_nonneg (by linarith) hp.le
  have hk : s.idx j x < (grid s.b s.g j).size :=
    (Nat.floor_lt (mul_nonneg hp.le hx.1)).mpr (mul_lt_of_lt_one_right hp hl)
  rw [add_div]
  exact s.trap j hx.1 _ _ (by rw [sub_self, abs_zero]; positivity) (s.adjacent j _ hk)

theorem node_dist (j k l : ℕ) (hk : k ≤ l) (hl : l ≤ (grid s.b s.g j).size) :
    |s.V j l - s.V j k| ≤ ((l : ℝ) - k) * (s.cap j / s.P j) := by
  induction l, hk using Nat.le_induction with
  | base => simp
  | succ l _ ih =>
    refine (abs_sub_le _ (s.V j l) _).trans ?_
    refine (add_le_add (s.adjacent j l hl) (ih (by omega))).trans_eq ?_
    push_cast
    ring

theorem osc (j : ℕ) {x y h : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hd : |x-y| ≤ h) :
    |s.F x - s.F y| ≤ h * s.cap j + (3*s.cap j + 4) / s.P j := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm] at hd ⊢
    exact this hy hx hd (le_of_not_ge hxy)
  have hp := s.pos j
  have hc := s.cap_nn j
  have hle : s.idx j y ≤ s.idx j x := Nat.floor_mono (mul_le_mul_of_nonneg_left hxy hp.le)
  have hu : (s.idx j x : ℝ) ≤ s.P j*x := Nat.floor_le (mul_nonneg hp.le hx.1)
  have hl : s.P j*y < s.idx j y + (1:ℝ) := Nat.lt_floor_add_one _
  have hn : s.idx j x ≤ (grid s.b s.g j).size :=
    Nat.cast_le (α := ℝ) |>.mp (hu.trans (mul_le_of_le_one_right hp.le hx.2))
  have he : (s.idx j x : ℝ) - s.idx j y ≤ s.P j*h+1 := by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hd).2 hp.le]
  refine (abs_sub_le _ (s.approx j x) _).trans (le_trans
    (add_le_add (s.close j hx) (abs_sub_le _ (s.approx j y) _)) ?_)
  rw [abs_sub_comm (s.approx j y)]
  refine (add_le_add le_rfl (add_le_add ((s.node_dist j _ _ hle hn).trans
    (mul_le_mul_of_nonneg_right he (div_nonneg hc hp.le))) (s.close j hy))).trans_eq ?_
  field_simp
  ring

#print axioms close
#print axioms osc
end Scheme
end Smooth
