module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip.Layer

/-! A summable reading with exponential rate `a` has at least half of
its mass inside a box of radius `64 / a`. The prefactor in the pointwise
exponential bound does not enter this radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip

open MeasureTheory ProbabilityTheory Finset StatisticalMechanics
open PhaseDiagram PhaseDiagram.Decay.Product.Axis PhaseDiagram.Decay.Radial

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {φ : Spin N → ℝ} {T : Site → ℝ}

open QFTInfra.LatticeMaximalCorrelation (signedPermutation signedPermutation_isometry)

private theorem side (h : IsReading ν φ T) (hs : Summable T)
    {a M : ℝ} (ha : 0 ≤ a) (he : ∀ x, T x * Real.exp (a * rad x) ≤ M)
    {R : ℕ} (hR : 64 ≤ a * R) (F : Finset Site) (i : Fin 3)
    (s : ℤ) (hsg : s = 1 ∨ s = -1) :
    16 * (∑ x ∈ F, if (R : ℤ) ≤ s * x i then T x else 0) ≤ ∑' x, T x := by
  let f := signedPermutation (Equiv.swap 0 i) (fun _ => s)
  let E := F.filter (fun x => (R : ℤ) ≤ s * x i)
  have hf : Function.Injective f :=
    (signedPermutation_isometry (Equiv.swap 0 i) (fun _ => s) (fun _ => hsg)).injective
  have hz : ∀ x ∈ E.image f, (R : ℤ) ≤ x 0 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    change (R : ℤ) ≤ s * y (Equiv.swap 0 i 0)
    rw [Equiv.swap_apply_left]
    exact (mem_filter.mp hy).2
  have ht := half h hs ha he hR hz
  rw [sum_image hf.injOn] at ht
  have hv (x : Site) : T (f x) = T x := h.cubic _ _ (fun _ => hsg) x
  simp only [hv,E,sum_filter] at ht
  exact ht

private theorem exterior (h : IsReading ν φ T) (hs : Summable T)
    {a M : ℝ} (ha : 0 ≤ a) (he : ∀ x, T x * Real.exp (a * rad x) ≤ M)
    {R : ℕ} (hR : 64 ≤ a * R) {F : Finset Site} (hf : ∀ x ∈ F, x ∉ box R) :
    16 * (∑ x ∈ F, T x) ≤ 6 * ∑' x, T x := by
  let f (x : Site) (i : Fin 3) :=
    (if (R : ℤ) ≤ x i then T x else 0) + (if (R : ℤ) ≤ -x i then T x else 0)
  have hf0 (x : Site) (i : Fin 3) : 0 ≤ f x i := by
    have := h.nonneg x
    unfold f
    split_ifs <;> positivity
  have hp (x : Site) (hx : x ∈ F) : T x ≤ ∑ i, f x i := by
    obtain ⟨k,hk⟩ := exists_rad x
    have hv := mt mem_box_iff.mpr (hf x hx)
    refine le_trans ?_ (single_le_sum (fun i _ => hf0 x i) (mem_univ k))
    have := h.nonneg x
    unfold f
    split_ifs <;> first | linarith only [this] | omega
  have hu (i : Fin 3) : 16 * (∑ x ∈ F, f x i) ≤ 2 * ∑' x, T x := by
    have h1 := side h hs ha he hR F i 1 (.inl rfl)
    have h2 := side h hs ha he hR F i (-1) (.inr rfl)
    simp only [one_mul,neg_one_mul] at h1 h2
    unfold f
    rw [sum_add_distrib,mul_add,two_mul]
    exact add_le_add h1 h2
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hp) (by norm_num : (0:ℝ) ≤ 16)).trans ?_
  rw [sum_comm,mul_sum]
  refine (sum_le_card_nsmul _ _ _ fun i _ => hu i).trans_eq ?_
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem truncate (h : IsReading ν φ T) (hs : Summable T)
    {a M : ℝ} (ha : 0 ≤ a) (he : ∀ x, T x * Real.exp (a * rad x) ≤ M)
    {R : ℕ} (hR : 64 ≤ a * R) :
    (∑' x, T x) ≤ 2 * ∑ x ∈ box R, T x := by
  have hh : (∑' x, T x) ≤ 6 / 16 * (∑' x, T x) + ∑ x ∈ box R, T x := by
    refine le_of_tendsto' hs.hasSum fun F => ?_
    let E := F ∪ box R
    have hf := exterior h hs ha he hR (F := E \ box R) fun _ hx => (mem_sdiff.mp hx).2
    have hl : ∑ x ∈ E \ box R, T x ≤ 6 / 16 * ∑' x, T x := by linarith only [hf]
    have hu : ∑ x ∈ F, T x ≤ ∑ x ∈ E, T x :=
      sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => h.nonneg _
    rw [← sum_sdiff (show box R ⊆ E from subset_union_right)] at hu
    exact hu.trans (add_le_add hl le_rfl)
  linarith only [hh,show 0 ≤ ∑' x, T x from tsum_nonneg h.nonneg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip
