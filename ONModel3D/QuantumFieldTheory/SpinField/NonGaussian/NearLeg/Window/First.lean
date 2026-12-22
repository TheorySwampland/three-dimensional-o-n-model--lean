module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Integral

/-! The marked first moment, uniformly in the volume and at a fixed
remote endpoint. Divide by an upper scale H, never by the finite
two-point function, which may be much smaller. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram Bridge Bridge.Arm
open Bridge.Occupation (time time_measurable time_bound SeparatedCharge)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos free_at_chi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ S : Finset Site}
  {m L R : ℕ} {ρ H K Z U : ℝ}

theorem Scale.first {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {w : Site → Ω → ℝ} (s : Scale m ρ L K) (hm : 0 < m) (hR : 0 < R)
    (hs : S ⊆ box R) (hu : 0 < U) (hz : 0 < Z)
    (hw : MarkedLaw μ w S m R ρ (Z * ((R:ℝ)^ρ * U)^m)) (hb : μ.real Set.univ ≤ 1) :
    (∫ t, (∑ x ∈ S, w x t) ∂μ) ≤
      (1 + K * (L:ℝ)^((3-ρ)*m)) * (Z^(1/(m:ℝ)) * ((R:ℝ)^3 * U)) := by
  have ht := hw.tendsto_moment 1
  simp only [pow_one] at ht
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  have h := s.lower hm hR hs hu hz (hw.average_mono n) (hw.rounded n) (show 1 ≤ m from hm)
  rw [hw.average_one,pow_one,pow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add_left hb _) (by positivity))

local notation "g" => freeGraph betaChi_pos.le Λ
local notation "σ" => XY.freeLaw betaChi Λ

private theorem total_le (hν : IsFreeBoundaryState betaChi ν)
    (a b : ↥Λ) (ha : a.val = 0) :
    (Occupation.law g a b).real Set.univ ≤ twoPoint ν b.val := by
  rw [Occupation.total_real,response_one]
  refine (Occupation.full hν _).trans_eq ?_
  rw [map_div,relabel_evaluation,relabel_evaluation,ha,Dipole.corr_dipole hν,
    zero_sub,Threshold.twoPoint_neg hν]

theorem Scale.finite_first (s : Scale m ρ L K) (hν : IsFreeBoundaryState betaChi ν)
    (a b : ↥Λ) (ha : a.val = 0) (hΛ : S ⊆ Λ) (hR : 0 < R) (hs : S ⊆ box R)
    (hm : Odd m) (hH : 0 < H) (hu : 0 < U) (hz : 0 < Z)
    (h₁ : 1 ≤ Z * ((R:ℝ)^ρ * U)^m) (hb : twoPoint ν b.val ≤ H)
    (hd : ∀ l : ℕ, 1 ≤ l → l ≤ R → SeparatedCharge ν 0 b.val S m l
      (Z * ((R:ℝ)^ρ * U)^m * ((l:ℝ)^(-ρ))^m * H)) :
    ∑ x ∈ S, visitMoment σ x b.val ≤
      2 * (1 + K * (L:ℝ)^((3-ρ)*m)) * (Z^(1/(m:ℝ)) * ((R:ℝ)^3 * U)) * H := by
  let μ := Occupation.law g a b
  let P := ENNReal.ofReal H⁻¹ • μ
  have : IsFiniteMeasure P := by
    constructor
    rw [show P = ENNReal.ofReal H⁻¹ • μ from rfl,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  have read (f : History ↥Λ → ℝ) : (∫ u, f u ∂P) = (∫ u, f u ∂μ) / H := by
    rw [show P = ENNReal.ofReal H⁻¹ • μ from rfl,integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hH.le),smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hh : P.real Set.univ ≤ 1 := by
    have ht := read (fun _ => 1)
    rw [integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at ht
    rw [ht,div_le_iff₀ hH,one_mul]
    exact (total_le hν a b ha).trans hb
  let j := retract (Λ := Λ) (show (0:Site) ∈ Λ from ha ▸ a.property)
  have hj (x) (hx : x ∈ S) : (j x).val = x := retract_val _ (hΛ hx)
  let w := fun x => time (j x)
  have hl : MarkedLaw P w S m R ρ (Z * ((R:ℝ)^ρ * U)^m) := by
    refine ⟨fun x _ => time_measurable _,fun x _ => time_bound _,?_,?_⟩
    · intro x _
      refine le_trans (integral_mono_of_nonneg
        (Eventually.of_forall fun u => pow_nonneg (time_bound (j x) u).1 m)
        (integrable_const (1:ℝ))
        (Eventually.of_forall fun u => pow_le_one₀ (time_bound (j x) u).1
          (time_bound (j x) u).2)) ?_
      rw [integral_const,smul_eq_mul,mul_one]
      exact hh.trans h₁
    · intro l h₀ h₂ t ht hp
      have hv (i) : (j (t i)).val = t i := hj _ (ht i)
      have ht' (i) : (j (t i)).val ∈ S := (hv i).symm ▸ ht i
      have hd' : Pairwise fun i k => Dipole.Label.Far l (j (t i)).val (j (t k)).val := by
        intro i k h
        rw [hv,hv]
        exact hp h
      rw [read,div_le_iff₀ hH]
      refine Occupation.free_odd hν a b (fun i => j (t i)) hm ht' hd' (by positivity) ?_
      rw [ha]; exact hd _ h₀ h₂
  have hi (x) : Integrable (w x) P :=
    (integrable_const (1:ℝ)).mono' (time_measurable _).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (time_bound _ _).1]; exact (time_bound _ _).2)
  have ht := s.first (by obtain ⟨k,hk⟩ := hm; omega) hR hs hu hz hl hh
  rw [integral_finsetSum S (fun x _ => hi x)] at ht
  have he (x) (hx : x ∈ S) : (∫ u, w x u ∂P) = visitMoment σ x b.val / 2 / H := by
    rw [read,Occupation.free_first a b (j x) ha,hj _ hx]
  rw [Finset.sum_congr rfl he,← Finset.sum_div,← Finset.sum_div,div_le_iff₀ hH] at ht
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
