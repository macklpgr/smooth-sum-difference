import BinCoding
import Regularity

open Finset MeasureTheory
noncomputable section
namespace Smooth.Scheme
variable (s : Scheme)

def meanBill (t : ℤ) (j : ℕ) := (∑ i, bill s.g t j i) / s.P j
def radius (t : ℤ) (j : ℕ) := j * (s.b j)^4 + t.natAbs + 4
def width (t : ℤ) (j : ℕ) : ℝ := 2 * (s.radius t j : ℝ) + 1

theorem radius_eq (t : ℤ) (j : ℕ) : (s.radius t j : ℝ) = s.cap j + |(t:ℝ)| + 4 := by
  unfold radius cap
  push_cast
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  simp

theorem near_bin (t : ℤ) (n j : ℕ) (hn : (2:ℝ)^n ≤ s.P j)
    (i : (grid s.b s.g j).Cell) {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1)
    (hi : s.idx j x = (grid s.b s.g j).index i) :
    |bin s.F t n x - ⌊(2:ℝ)^n * ((grid s.b s.g j).project t i : ℝ) / s.P j⌋| ≤
      (s.radius t j : ℤ) := by
  have hp := s.pos j
  have h1 := s.close j (Set.Ico_subset_Icc_self hx)
  rw [approx, hi, V, ← (grid_nodes s.g s.gz j i).1] at h1
  have hu : |x - ((grid s.b s.g j).index i : ℝ) / s.P j| ≤ 1 / s.P j := by
    rw [← hi, idx, ← mul_le_mul_iff_left₀ hp, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp,
      sub_mul, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne', mul_comm x]
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_nonneg hp.le hx.1)))]
    linarith [Nat.lt_floor_add_one (s.P j*x)]
  let a := (2:ℝ)^n * (s.F x + t*x)
  let b := (2:ℝ)^n * ((grid s.b s.g j).project t i : ℝ) / s.P j
  have hd : |a - b| ≤ s.cap j + 2 + |(t:ℝ)| := by
    rw [show a - b = (2:ℝ)^n * ((s.F x - (grid s.b s.g j).left i / s.P j) +
      t * (x - (grid s.b s.g j).index i / s.P j)) by
        unfold a b Grid.project
        push_cast
        ring, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^n)]
    have hh := mul_le_mul_of_nonneg_left hu (abs_nonneg (t:ℝ))
    rw [← abs_mul] at hh
    refine (mul_le_mul hn ((abs_add_le _ _).trans (add_le_add h1 hh))
      (abs_nonneg _) hp.le).trans_eq ?_
    field_simp
  change |⌊a⌋ - ⌊b⌋| ≤ _
  have hb : |(⌊a⌋:ℝ) - ⌊b⌋| ≤ (s.radius t j : ℝ) := by
    rw [s.radius_eq, abs_le]
    have := abs_le.mp hd
    constructor <;> linarith [Int.floor_le a, Int.floor_le b,
      Int.lt_floor_add_one a, Int.lt_floor_add_one b]
  exact_mod_cast hb

theorem entropy_bound (hs : s.Slow) (t : ℤ) (n j : ℕ) (hn : (2:ℝ)^n ≤ s.P j) :
    shannon (bin s.F t n) ≤ s.meanBill t j + Real.log (s.width t j) + 1 := by
  let _ := book s.g t j
  let G := grid s.b s.g j
  choose e he using decode_grid s.g t s.mono (fun i => s.big (i+1)) j
  let center (p : Transcript s.g t j) : ℤ :=
    ⌊(2:ℝ)^n * ((decode s.g t j p).1 : ℝ) / s.P j⌋
  let R := s.radius t j
  let A (p : Transcript s.g t j) := Icc (center p - (R:ℤ)) (center p + (R:ℤ))
  let U (i : G.Cell) := Set.Ico ((G.index i : ℝ) / s.P j) ((G.index i + (1:ℝ)) / s.P j)
  have hp := s.pos j
  have cover : Set.Ico (0:ℝ) 1 ⊆ ⋃ i, U i := by
    intro x hx
    have hk : s.idx j x < G.size :=
      (Nat.floor_lt (mul_nonneg hp.le hx.1)).mpr (mul_lt_of_lt_one_right hp hx.2)
    have hm := mem_range.mpr hk
    rw [← (grid_index s.g (fun _ => NeZero.pos _) j).1] at hm
    obtain ⟨i,_,hi⟩ := mem_image.mp hm
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change G.index i = s.idx j x at hi
    unfold U; rw [hi, Set.mem_Ico, div_le_iff₀ hp, lt_div_iff₀ hp, mul_comm x]
    exact ⟨Nat.floor_le (mul_nonneg hp.le hx.1), Nat.lt_floor_add_one _⟩
  have vol (i) : volume.real (U i) ≤ 1 / s.P j := by
    unfold U; rw [Real.volume_real_Ico, max_le_iff, ← sub_div]
    simp only [add_sub_cancel_left]
    exact ⟨le_rfl, by positivity⟩
  have size (p) : (#(A p) : ℝ) ≤ s.width t j := by
    unfold A; rw [Int.card_Icc]
    change _ ≤ 2*(R:ℝ)+1
    exact_mod_cast (show (center p + (R:ℤ) + 1 - (center p - (R:ℤ))).toNat ≤ 2*R+1 by omega)
  have ok (i) (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) (hi : x ∈ U i) :
      bin s.F t n x ∈ A (e i) := by
    unfold U at hi; rw [Set.mem_Ico, div_le_iff₀ hp, lt_div_iff₀ hp, mul_comm x] at hi
    have id : s.idx j x = G.index i := Nat.floor_eq_iff (mul_nonneg hp.le hx.1) |>.mpr hi
    have hnear := abs_le.mp (s.near_bin t n j hn i hx id)
    unfold A; unfold center; rw [mem_Icc, (he i).2.1]
    dsimp [R]
    omega
  have hc := bin_coding _ (measurable_bin (s.continuous hs) t n) U
    (fun _ => measurableSet_Ico) cover (fun i => by unfold U; finiteness) _ vol e
    (prob s.g t j) (prob_pos s.g t j) (prob_sum s.g t j) A _
    (by unfold width; simp) size ok
  refine hc.trans_eq ?_
  have eq (i) := bill_eq s.g t j i _ (he i).1
  simp_rw [eq]
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, meanBill]
  change 1 / s.P j * (_ + s.P j * _) + 1 = _
  field_simp
  rfl

#print axioms entropy_bound
end Smooth.Scheme
