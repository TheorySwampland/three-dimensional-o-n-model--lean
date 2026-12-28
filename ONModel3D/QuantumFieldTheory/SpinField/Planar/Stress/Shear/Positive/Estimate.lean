module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Residual

/-! Three projections in the order in which they occur in the
Taylor expansion of the response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


variable {J : Set Points} {ε : ℝ}

def projection (K : Kernel 2) (Δ : ℝ) : Fin 3 → Points → ℝ → Magnetic K Δ :=
  ![residual K Δ, fun v t => (1/2:ℝ) • oddPart K Δ v.1 v.2 t, fluctuation K Δ]

def order (k : Fin 3) : ℕ := 3 - k.val

theorem power_small (hΔ : 1/2 < Δ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ^ (2*Δ-1) < ε := by
  have h₀ : 0 < 2*Δ-1 := by linarith
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := ht.rpow_const (p := 2*Δ-1) (Or.inr h₀.le)
  rw [Real.zero_rpow h₀.ne'] at he
  exact he.eventually_lt_const hε

theorem shear_uniform (hJ : IsCompact J) (hP : Regular J)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v ∈ J,
      Real.sqrt (shearSquare (K 4) Δ (t * radius (mid v))) ≤ Real.sqrt B + ε := by
  obtain ⟨A,hA⟩ := hJ.exists_bound_of_continuousOn (continuous_radius.comp continuous_mid).continuousOn
  obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hb.sqrt.eventually_le_const (lt_add_of_pos_right _ hε))
  have ha : 0 < |A| + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr ha)] with t ht v hv
  have hp : 0 < radius (mid v) := radius_pos (half_ne (hP v hv).2.2)
  have he : radius (mid v) ≤ |A| := (le_abs_self _).trans ((hA v hv).trans (le_abs_self A))
  exact hs ⟨mul_pos ht.1 hp, (mul_le_mul_of_nonneg_left (he.trans
    (le_add_of_nonneg_right one_pos.le)) ht.1.le).trans_lt ((lt_div_iff₀ ha).mp ht.2)⟩

theorem power_shift {t α β : ℝ} (ht : 0 < t) (n : ℕ)
    (he : α = β + (n:ℝ)) : t ^ α = t ^ β * t ^ n := by
  rw [he, Real.rpow_add ht, Real.rpow_natCast]

/-- One constant for all three Taylor orders, all sufficiently small
positive radii and the whole prescribed compact geometry. -/
theorem projection_estimate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hJ : IsCompact J) (hP : Regular J)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v ∈ J, ∀ k : Fin 3,
      ‖projection K Δ k v t‖ ≤ C * (Real.sqrt B + ε) * t ^ order k := by
  obtain ⟨C,hC,hc⟩ := residual_uniform hν hS h hJ hP
  obtain ⟨D,hD,hd⟩ := odd_uniform hν hS h hJ hP
  obtain ⟨F,hF,hf⟩ := fluctuation_uniform hν hS h hJ hP
  let L := 2*C + D + F
  refine ⟨L, by unfold L; positivity, fun ε hε => ?_⟩
  filter_upwards [self_mem_nhdsWithin, hc, hd, hf, power_small h.lower hε,
    shear_uniform hJ hP hb hε] with t ht h₀ h₁ h₂ hs hu v hv k
  change 0 < t at ht
  have he : t ^ (2*Δ-1) ≤ Real.sqrt B + ε :=
    hs.le.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  fin_cases k
  · change ‖residual K Δ v t‖ ≤ L * (Real.sqrt B + ε) * t ^ 3
    refine (h₀ v hv).trans ?_
    rw [power_shift (α := 2*Δ+2) (β := 2*Δ-1) ht 3 (by norm_num; ring)]
    apply le_trans (b := C * ((Real.sqrt B + ε) * t^3 + t^3 * (Real.sqrt B + ε)))
    · gcongr
      exact hu v hv
    rw [show C * ((Real.sqrt B + ε) * t^3 + t^3 * (Real.sqrt B + ε)) =
      2*C * (Real.sqrt B + ε) * t^3 by ring]
    gcongr
    unfold L
    linarith
  · change ‖(1/2:ℝ) • oddPart K Δ v.1 v.2 t‖ ≤ L * (Real.sqrt B + ε) * t ^ 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    refine (mul_le_mul_of_nonneg_left (h₁ v hv) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
    rw [power_shift (α := 2*Δ+1) (β := 2*Δ-1) ht 2 (by norm_num; ring),
      ← mul_assoc, ← mul_assoc]
    gcongr
    unfold L
    linarith
  · change ‖fluctuation K Δ v t‖ ≤ L * (Real.sqrt B + ε) * t ^ 1
    refine (h₂ v hv).trans ?_
    rw [power_shift (α := 2*Δ) (β := 2*Δ-1) ht 1 (by norm_num), ← mul_assoc]
    gcongr
    unfold L
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
