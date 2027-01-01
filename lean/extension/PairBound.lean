import Coarsening
import RationalConstruction

open Finset MeasureTheory
noncomputable section
namespace Smooth

/-- A finite measurable observable on the half-open unit interval. -/
structure FiniteLaw (f : ℝ → ℤ) where
  bins : Finset ℤ
  covers : ∀ x ∈ Set.Ico (0:ℝ) 1, f x ∈ bins
  meas : ∀ z, MeasurableSet (atom f z)

variable {f g : ℝ → ℤ}

theorem finite_atom (f : ℝ → ℤ) (z : ℤ) : volume (atom f z) ≠ ⊤ :=
  ne_top_of_le_ne_top (show volume (Set.Ico (0:ℝ) 1) ≠ ⊤ by finiteness)
    (measure_mono Set.inter_subset_left)

theorem FiniteLaw.partition (h : FiniteLaw f) (S : Set ℝ)
    (hm : MeasurableSet S) (hs : S ⊆ Set.Ico (0:ℝ) 1) :
    ∑ i ∈ h.bins, volume.real (S ∩ atom f i) = volume.real S := by
  have hd : Set.PairwiseDisjoint (↑h.bins) (fun i => S ∩ atom f i) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj =>
      hij ((show f x = i from hi.2.2).symm.trans hj.2.2)
  rw [← measureReal_biUnion_finset hd (fun i _ => hm.inter (h.meas i))
    (fun i _ => ne_top_of_le_ne_top (finite_atom f i) (measure_mono Set.inter_subset_right))]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hx
    exact hi.1
  · intro hx
    exact Set.mem_iUnion₂.mpr ⟨f x,h.covers x (hs hx),hx,hs hx,rfl⟩

theorem FiniteLaw.total (h : FiniteLaw f) : ∑ i ∈ h.bins, massAt f i = 1 := by
  have hh := h.partition (Set.Ico 0 1) measurableSet_Ico (Set.Subset.refl _)
  have hi (i) : Set.Ico (0:ℝ) 1 ∩ atom f i = atom f i :=
    Set.inter_eq_self_of_subset_right Set.inter_subset_left
  simp only [hi, Real.volume_real_Ico, sub_zero, max_eq_left zero_le_one] at hh
  exact hh

def joint (f g : ℝ → ℤ) (i j : ℤ) := volume.real (atom f i ∩ atom g j)

theorem pair_cost (hf : FiniteLaw f) (hg : FiniteLaw g)
    (C : ℝ) (hc : 0 < C) (h : ∀ i j, joint f g i j ≤ C) :
    -Real.log C ≤ shannon f + shannon g := by
  let p := massAt f
  let q := massAt g
  let r := joint f g
  have row (i) : ∑ j ∈ hg.bins, r i j = p i :=
    hg.partition _ (hf.meas i) Set.inter_subset_left
  have col (j) : ∑ i ∈ hf.bins, r i j = q j := by
    simp only [r, joint, Set.inter_comm _ (atom g j)]
    exact hf.partition _ (hg.meas j) Set.inter_subset_left
  have key (i j) :
      r i j * (-Real.log C) ≤
        r i j * (-Real.log (p i)) + r i j * (-Real.log (q j)) + p i*q j - r i j := by
    have hp : 0 ≤ p i := measureReal_nonneg
    have hq : 0 ≤ q j := measureReal_nonneg
    rcases (show 0 ≤ r i j from measureReal_nonneg).eq_or_lt with hz | hz
    · simpa [← hz] using mul_nonneg hp hq
    have hi : 0 < p i := hz.trans_le (measureReal_mono Set.inter_subset_left (finite_atom f i))
    have hj : 0 < q j := hz.trans_le (measureReal_mono Set.inter_subset_right (finite_atom g j))
    have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hi hj) hc)
    rw [Real.log_div (mul_pos hi hj).ne' hc.ne', Real.log_mul hi.ne' hj.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hz.le
    have hh : r i j * (p i * q j / C) ≤ p i * q j :=
      (mul_le_mul_of_nonneg_right (h i j) (div_nonneg (mul_nonneg hp hq) hc.le)).trans_eq
        (mul_div_cancel₀ _ hc.ne')
    linarith
  have hh := sum_le_sum (s := hf.bins) fun i _ =>
    sum_le_sum (s := hg.bins) fun j _ => key i j
  have tot : ∑ i ∈ hf.bins, p i = 1 := hf.total
  have tot' : ∑ j ∈ hg.bins, q j = 1 := hg.total
  have sumq : (∑ i ∈ hf.bins, ∑ j ∈ hg.bins, r i j * (-Real.log (q j))) = shannon g := by
    rw [sum_comm, shannon_sum hg.covers]
    simp_rw [← sum_mul, col]
    rfl
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, row, tot, tot',
    one_mul, mul_one] at hh
  rw [shannon_sum hf.covers]
  change -Real.log C ≤ (∑ i ∈ hf.bins, p i * (-Real.log (p i))) + shannon g
  linarith only [hh,sumq]

#print axioms pair_cost

theorem law_bin {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 1)) (t : ℝ) (n : ℕ) :
    Nonempty (FiniteLaw (realBin F t n)) := by
  let G := fun x => F x + t*x
  have hg : ContinuousOn G (Set.Icc 0 1) :=
    hF.add (continuousOn_const.mul continuousOn_id)
  obtain ⟨S,hS⟩ := bin_range hg 0 n
  have eq : realBin F t n = bin G 0 n := by
    funext x
    simp [realBin, bin, G]
  rw [eq]
  exact ⟨⟨S,hS,measurable_bin hg 0 n⟩⟩

theorem pair_lower {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 1))
    {t u : ℝ} (htu : u < t) (n : ℕ) :
    (n:ℝ)*Real.log 2 + Real.log (t-u) - Real.log 2 ≤
      shannon (realBin F t n) + shannon (realBin F u n) := by
  obtain ⟨hf⟩ := law_bin hF t n
  obtain ⟨hg⟩ := law_bin hF u n
  let K := (2:ℝ)^n*(t-u)
  have htu' := sub_pos.mpr htu
  have hk : 0 < K := by unfold K; positivity
  have hb (i j) : joint (realBin F t n) (realBin F u n) i j ≤ 2/K := by
    let a := ((i:ℝ)-j-1) / K
    let b := ((i:ℝ)-j+1) / K
    have hs : atom (realBin F t n) i ∩ atom (realBin F u n) j ⊆ Set.Ico a b := by
      intro x hx
      have hi : ⌊(2:ℝ)^n * (F x + t*x)⌋ = i := hx.1.2
      have hj : ⌊(2:ℝ)^n * (F x + u*x)⌋ = j := hx.2.2
      have hi' := Int.floor_eq_iff.mp hi
      have hj' := Int.floor_eq_iff.mp hj
      unfold a b
      rw [Set.mem_Ico, div_le_iff₀ hk, lt_div_iff₀ hk]
      unfold K
      constructor <;> linarith
    refine (measureReal_mono (μ := volume) hs).trans ?_
    rw [Real.volume_real_Ico, max_le_iff]
    exact ⟨le_of_eq (by unfold a b; ring), by positivity⟩
  refine le_trans (le_of_eq ?_) (pair_cost hf hg (2/K) (by positivity) hb)
  rw [Real.log_div (by norm_num) hk.ne']
  unfold K
  rw [Real.log_mul (by positivity) htu'.ne', Real.log_pow]
  ring

#print axioms pair_lower
end Smooth

namespace Smooth
open Filter

/-- The two-projection benchmark at all sufficiently fine resolutions. -/
theorem eventual_half {T : Finset ℚ} (hT : T.Nonempty) {t u : ℚ}
    (ht : t ∈ T) (hu : u ∈ T) (hlt : u < t)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 1)) {q : ℝ} (hq : q < 1/2) :
    ∀ᶠ n in atTop, q ≤ rationalRate T hT F n := by
  let C := Real.log 2 - Real.log ((t:ℝ) - (u:ℝ))
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp : 0 < (1-2*q)*Real.log 2 := mul_pos (by linarith) h2
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (C / ((1-2*q)*Real.log 2)))] with n hn hc
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have bound (v : ℚ) (hv : v ∈ T) :
      shannon (realBin F v n) ≤ rationalRate T hT F n * ((n:ℝ)*Real.log 2) :=
    (div_le_iff₀ (mul_pos hn' h2)).mp
      (le_sup' (s := T) (fun a => shannon (realBin F a n) / ((n:ℝ)*Real.log 2)) hv)
  have hh := (div_le_iff₀ hp).mp hc
  unfold C at hh
  apply (mul_le_mul_iff_left₀ (mul_pos hn' h2)).mp
  linarith only [bound t ht, bound u hu, hh,
    pair_lower hF (show (u:ℝ) < t by exact_mod_cast hlt) n]

#print axioms eventual_half
end Smooth
