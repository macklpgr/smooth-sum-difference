import Entropy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.Floor

open Finset MeasureTheory
noncomputable section
namespace Smooth

/-- Entropy in nats of an integer-valued observable of uniform input. -/
def massAt (f : ℝ → ℤ) (z : ℤ) := volume.real (Set.Ico 0 1 ∩ f ⁻¹' {z})
def shannon (f : ℝ → ℤ) := ∑' z, massAt f z * (-Real.log (massAt f z))

def bin (F : ℝ → ℝ) (t : ℤ) (n : ℕ) (x : ℝ) : ℤ :=
  ⌊(2:ℝ)^n * (F x + t*x)⌋

theorem mass_bounds (f : ℝ → ℤ) (z : ℤ) : 0 ≤ massAt f z ∧ massAt f z ≤ 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  refine (measureReal_mono (μ := volume) (Set.inter_subset_left
    (s := Set.Ico (0:ℝ) 1) (t := f ⁻¹' {z}))).trans ?_
  simp [Real.volume_real_Ico]

variable {ι C : Type} [Fintype ι] [Fintype C]

/-- Each codeword permits a list of at most K bins. The panel for a
codeword may consist of many cells. -/
theorem bin_coding (f : ℝ → ℤ)
    (hf : ∀ z, MeasurableSet (Set.Ico (0:ℝ) 1 ∩ f ⁻¹' {z}))
    (U : ι → Set ℝ) (hu : ∀ i, MeasurableSet (U i))
    (hc : Set.Ico 0 1 ⊆ ⋃ i, U i)
    (hv : ∀ i, volume (U i) ≠ ⊤)
    (a : ℝ) (ha : ∀ i, volume.real (U i) ≤ a)
    (e : ι → C) (w : C → ℝ) (hw : ∀ c, 0 < w c) (hs : ∑ c, w c ≤ 1)
    (A : C → Finset ℤ) (K : ℝ) (hk : 1 ≤ K) (hA : ∀ c, (#(A c) : ℝ) ≤ K)
    (he : ∀ i, ∀ x ∈ Set.Ico 0 1, x ∈ U i → f x ∈ A (e i)) :
    shannon f ≤ (∑ i, a * (-Real.log (w (e i)) + Real.log K)) + 1 := by
  classical
  let r (c : C) (z : ℤ) := if z ∈ A c then w c / K else 0
  let q (z : ℤ) := ∑ c, r c z
  have kp : 0 < K := by linarith
  have rn (c z) : 0 ≤ r c z := by
    unfold r
    split
    · exact div_nonneg (hw c).le kp.le
    · exact le_rfl
  have qn (z) : 0 ≤ q z := sum_nonneg fun c _ => rn c z
  have qs (D : Finset ℤ) : ∑ z ∈ D, q z ≤ 1 := by
    unfold q
    rw [sum_comm]
    refine le_trans (sum_le_sum fun c _ => ?_) hs
    refine (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := A c))
      (fun z _ _ => rn c z)).trans ?_
    unfold r
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hsub : ((D ∪ A c).filter fun z => z ∈ A c) ⊆ A c :=
      fun z hz => (mem_filter.mp hz).2
    exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hsub)).trans (hA c))
      (div_nonneg (hw c).le kp.le)).trans_eq (mul_div_cancel₀ _ kp.ne')
  let E (z : ℤ) (i : ι) := (Set.Ico (0:ℝ) 1 ∩ f ⁻¹' {z}) ∩ U i
  have em (z i) : MeasurableSet (E z i) := (hf z).inter (hu i)
  have ef (z i) : volume (E z i) ≠ ⊤ :=
    ne_top_of_le_ne_top (hv i) (measure_mono Set.inter_subset_right)
  have pm (z : ℤ) : massAt f z ≤ ∑ i, volume.real (E z i) := by
    have eq : Set.Ico (0:ℝ) 1 ∩ f ⁻¹' {z} = ⋃ i, E z i := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hc hx.1)
        exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩
      · intro hx
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
        exact hi.1
    rw [massAt, eq]
    exact measureReal_iUnion_fintype_le _
  have row (D : Finset ℤ) (i : ι) : ∑ z ∈ D, volume.real (E z i) ≤ a := by
    have hd : Set.PairwiseDisjoint (↑D) (fun z => E z i) := by
      intro z _ y _ h
      exact Set.disjoint_left.mpr fun x hx hy =>
        h ((show f x = z from hx.1.2).symm.trans hy.1.2)
    rw [← measureReal_biUnion_finset hd (fun z _ => em z i) (fun z _ => ef z i)]
    refine (measureReal_mono ?_ (hv i)).trans (ha i)
    exact Set.iUnion₂_subset fun _ _ => Set.inter_subset_right
  let cost (i : ι) := -Real.log (w (e i)) + Real.log K
  have cn (i) : 0 ≤ cost i := by
    have hw1 := (single_le_sum (s := univ) (f := w) (fun c _ => (hw c).le)
      (mem_univ (e i))).trans hs
    exact add_nonneg (neg_nonneg.mpr (Real.log_nonpos (hw _).le hw1)) (Real.log_nonneg hk)
  have localQ (z i) (h : volume.real (E z i) ≠ 0) : w (e i) / K ≤ q z := by
    obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp (show E z i ≠ ∅ by
      intro hh; apply h; rw [hh, measureReal_empty])
    have hm := he i x hx.1.1 hx.2
    rw [show f x = z from hx.1.2] at hm
    simpa only [r, ite_eq_left hm] using
      (single_le_sum (s := univ) (f := fun c => r c z) (fun c _ => rn c z) (mem_univ (e i)))
  have key (z) : massAt f z * (-Real.log (massAt f z)) ≤
      (∑ i, volume.real (E z i) * cost i) + q z := by
    rcases (mass_bounds f z).1.eq_or_lt with hz | hz
    · rw [← hz, zero_mul]
      exact add_nonneg (sum_nonneg fun i _ => mul_nonneg measureReal_nonneg (cn i)) (qn z)
    have qp : 0 < q z := by
      by_contra! h
      have h0 (i) : volume.real (E z i) = 0 := by
        by_contra hh
        exact (div_pos (hw _) kp).not_ge ((localQ z i hh).trans h)
      have hh := pm z
      simp only [h0, sum_const_zero] at hh
      exact hz.not_ge hh
    have q1 : q z ≤ 1 := by simpa using qs {z}
    have hlog := Real.log_le_sub_one_of_pos (div_pos qp hz)
    rw [Real.log_div qp.ne' hz.ne'] at hlog
    have hg := mul_le_mul_of_nonneg_left hlog hz.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hz.ne'] at hg
    refine le_trans (b := massAt f z * (-Real.log (q z)) + q z) (by linarith) ?_
    refine add_le_add ?_ le_rfl
    refine (mul_le_mul_of_nonneg_right (pm z)
      (neg_nonneg.mpr (Real.log_nonpos qp.le q1))).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    by_cases h : volume.real (E z i) = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    have hq := Real.log_le_log (div_pos (hw _) kp) (localQ z i h)
    rw [Real.log_div (hw _).ne' kp.ne'] at hq
    unfold cost
    linarith
  have bound (D : Finset ℤ) :
      ∑ z ∈ D, massAt f z * (-Real.log (massAt f z)) ≤ (∑ i, a * cost i) + 1 := by
    refine (sum_le_sum fun z _ => key z).trans ?_
    rw [sum_add_distrib, sum_comm]
    refine add_le_add (sum_le_sum fun i _ => ?_) (qs D)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (row D i) (cn i)
  exact (summable_of_sum_le (fun z => mul_nonneg (mass_bounds f z).1
    (neg_nonneg.mpr (Real.log_nonpos (mass_bounds f z).1 (mass_bounds f z).2))) bound
      ).tsum_le_of_sum_le bound

#print axioms bin_coding
end Smooth

namespace Smooth
open MeasureTheory
theorem measurable_bin {F : ℝ → ℝ} (hf : ContinuousOn F (Set.Icc 0 1))
    (t : ℤ) (n : ℕ) (z : ℤ) :
    MeasurableSet (Set.Ico (0:ℝ) 1 ∩ bin F t n ⁻¹' {z}) := by
  classical
  let G := (Set.Ico (0:ℝ) 1).piecewise F (fun _ => 0)
  have hm : Measurable G := (hf.mono Set.Ico_subset_Icc_self).measurable_piecewise
    continuousOn_const measurableSet_Ico
  have hb : Measurable (bin G t n) := Int.measurable_floor.comp
    (measurable_const.mul (hm.add (measurable_const.mul measurable_id)))
  have eq : Set.Ico (0:ℝ) 1 ∩ bin F t n ⁻¹' {z} = Set.Ico 0 1 ∩ bin G t n ⁻¹' {z} := by
    ext x
    by_cases hx : x ∈ Set.Ico (0:ℝ) 1
    · simp [hx, bin, G]
    · simp [hx]
  rw [eq]
  exact measurableSet_Ico.inter (hb (measurableSet_singleton _))
end Smooth
