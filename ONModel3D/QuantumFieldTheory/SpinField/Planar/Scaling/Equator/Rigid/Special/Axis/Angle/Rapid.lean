module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Finite
public import OSReconstruction.SCV.PaleyWienerSchwartz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Arbitrary real test windows have finite absolute energy moments.
The flat Fourier transform uses the same sign and physical frequency
as the joint spectral chart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open Critical MeasureTheory Margin QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (EnergyPoint)
open Reading (event event_preserving read)
open scoped Topology

theorem flat (F : RealTest) (z : EnergyPoint) :
    read (windowOf F) z =
      physicsFourierFlatCLM (JointField.complexify F) ![z.1,z.2 0,z.2 1] := by
  let g := Reading.source (windowOf F) z
  change (∫ p, g p) = _
  rw [← physicsFourierFlatCLM_integral,← event_preserving.integral_comp
    event.toHomeomorph.toMeasurableEquiv.measurableEmbedding g]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [g,Reading.source,windowOf,Function.comp_apply]
  rw [event.symm_apply_apply,mul_comm]
  change Boost.wave (x 0*z.1 + x 1*z.2 0 + x 2*z.2 1) * (F x : ℂ) = _
  change _ = Complex.exp _ * (F x : ℂ)
  rw [Boost.wave]
  congr 2
  simp [Fin.sum_univ_succ,add_assoc]

private theorem weighted (F : RealTest) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : EnergyPoint, 0 ≤ z.1 →
      (1 + z.1)^k * ‖read (windowOf F) z‖ ≤ B := by
  let f := physicsFourierFlatCLM (JointField.complexify F)
  refine ⟨2 ^ k * ((Finset.Iic (k,0)).sup fun m =>
    SchwartzMap.seminorm ℝ m.1 m.2) f,mul_nonneg (by positivity) (apply_nonneg _ _),?_⟩
  intro z hz
  let ξ : Point 2 := ![z.1,z.2 0,z.2 1]
  have h : z.1 ≤ ‖ξ‖ := by
    simpa only [ξ,Matrix.cons_val_zero,Real.norm_eq_abs,abs_of_nonneg hz] using norm_le_pi_norm ξ 0
  rw [flat]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add_right h 1) k) (norm_nonneg _)).trans ?_
  simpa only [norm_iteratedFDeriv_zero] using
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,0)) (k := k) (n := 0)
      le_rfl le_rfl f ξ

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ}

theorem rapid (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    {F : RealTest} (hf : HasCompactSupport ⇑F) (k : ℕ) :
    Integrable (fun z => z.1^k * ‖read (windowOf F) z‖) σ := by
  obtain ⟨K,hK⟩ := exists_nat_gt q
  obtain ⟨B,hB,h⟩ := weighted F (K+k)
  have ht := ((Spectral.tail_integrable hq hK).smul_measure ENNReal.ofReal_ne_top).mono_measure hcap
  have hp := (Measure.absolutelyContinuous_of_le_smul hcap).ae_le (Spectral.positive q)
  rw [← hm] at ht hp
  have hz : ∀ᵐ z ∂σ, 0 < z.1 :=
    (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioi).mp hp
  have hr := Reading.read_continuous (windowOf_smooth F).continuous (windowOf_compact hf)
  refine ((ht.comp_measurable measurable_fst).const_mul B).mono'
    (((continuous_fst.pow k).mul hr.norm).aestronglyMeasurable) ?_
  filter_upwards [hz] with z hpos
  rw [Real.norm_of_nonneg (by positivity)]
  change _ ≤ B * Spectral.tail K z.1
  calc
    _ ≤ (1+z.1)^k * (B / (1+z.1)^(K+k)) :=
      mul_le_mul (pow_le_pow_left₀ hpos.le (le_add_of_nonneg_left zero_le_one) k)
        ((le_div_iff₀' (by positivity)).mpr (h z hpos.le)) (norm_nonneg _) (by positivity)
    _ = B * Spectral.tail K z.1 := by
      rw [Spectral.tail,pow_add]
      field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
