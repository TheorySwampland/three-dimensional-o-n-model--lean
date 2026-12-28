module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Choose a version of each limiting reading on the joined magnetic
records. Only finitely many such choices are needed for one cylinder. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary.Limit

open Critical MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (info)
open scoped Topology

variable {U : Set (Point 2)} {μ : FieldLaw 2} {X : Field 2 → ℝ}

theorem reading {f : SpinTest 2} (_hf : HasCompactSupport ⇑f)
    (h : ∃ Z : ℕ → Field 2 → ℝ,
      (∀ n, Measurable[info U ⊔ info (closure U)ᶜ] (Z n)) ∧
      (∀ n, Integrable (fun ω : Field 2 => (ω f - Z n ω)^2) μ.toMeasure) ∧
      Tendsto (fun n => ∫ ω : Field 2, (ω f - Z n ω)^2 ∂μ.toMeasure) atTop (𝓝 0)) :
    ∃ Y : Field 2 → ℝ, Measurable[info U ⊔ info (closure U)ᶜ] Y ∧
      (fun ω : Field 2 => ω f) =ᵐ[μ.toMeasure] Y := by
  obtain ⟨Z,hm,hi,ht⟩ := h
  have he : TendstoInMeasure μ.toMeasure Z atTop (fun ω => ω f) := by
    refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
    have hp := sq_pos_of_pos hε
    have hl := ht.div_const (ε^2)
    rw [zero_div] at hl
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hl
    refine (le_div_iff₀ hp).mpr ?_
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hp.le).trans
      (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi n) (ε^2))
    intro ω hω
    change ε ≤ ‖Z n ω - ω f‖ at hω
    rw [Real.norm_eq_abs,abs_sub_comm] at hω
    exact (pow_le_pow_left₀ hε.le hω 2).trans_eq (sq_abs _)
  obtain ⟨u,_,hu⟩ := he.exists_seq_tendsto_ae
  refine ⟨fun ω => limUnder atTop (fun i => Z (u i) ω),?_,?_⟩
  · let : MeasurableSpace (Field 2) := info U ⊔ info (closure U)ᶜ
    exact (StronglyMeasurable.limUnder (l := atTop)
      (f := fun i => Z (u i)) (fun i => (hm (u i)).stronglyMeasurable)).measurable
  exact hu.mono fun _ hω => hω.limUnder_eq.symm

theorem cylinder
    (h : ∀ f : SpinTest 2, HasCompactSupport ⇑f → ∃ Z : ℕ → Field 2 → ℝ,
      (∀ n, Measurable[info U ⊔ info (closure U)ᶜ] (Z n)) ∧
      (∀ n, Integrable (fun ω : Field 2 => (ω f - Z n ω)^2) μ.toMeasure) ∧
      Tendsto (fun n => ∫ ω : Field 2, (ω f - Z n ω)^2 ∂μ.toMeasure) atTop (𝓝 0))
    (hX : Strong.Exterior.Cylinder Set.univ X) :
    ∃ Y : Field 2 → ℝ, Measurable[info U ⊔ info (closure U)ᶜ] Y ∧ X =ᵐ[μ.toMeasure] Y := by
  obtain ⟨s,P,rfl⟩ := hX
  choose Z hm he using fun i : ↥s => reading i.val.property.1 (h i.val.val i.val.property.1)
  refine ⟨fun ω => P (fun i => Z i ω),?_,?_⟩
  · let : MeasurableSpace (Field 2) := info U ⊔ info (closure U)ᶜ
    exact P.continuous.measurable.comp (Measurable.of_eval hm)
  filter_upwards [ae_all_iff.mpr he] with ω hω
  exact congrArg P (funext hω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary.Limit
