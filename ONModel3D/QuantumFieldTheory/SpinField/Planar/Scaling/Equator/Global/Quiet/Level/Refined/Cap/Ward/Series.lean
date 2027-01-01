module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Atom
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The time-zero insertion need only be tested on replicated magnetic
words. Exponential integrability justifies the sum against any L² row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter Real
open Selection.Letter.Packet.Field
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window renaming raw → monomial
open Stress.Shear.Net.Law (memLp_exp product_ae)
open Stress.Geometry.Probe (component_compact)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

def copies (f : RealTest) (n : ℕ) : Block := ⟨n,fun _ => 0,fun _ => f⟩

theorem copies_ae (f : RealTest) (n : ℕ) :
    ⇑(monomial s.regular.products (copies f n)) =ᵐ[μ]
      fun ω => ω (componentTest 0 f)^n := by
  filter_upwards [Stress.Shear.Net.Law.product_ae s.regular.products (copies f n).tests] with ω hω
  refine hω.trans ?_
  change (∏ _ : Fin n, ω (componentTest 0 f)) = _
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem expansion (Z : Radial.Ambient Q) (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    HasSum (fun n : ℕ => ((n.factorial:ℝ)⁻¹ * (c/gain Q)^n) *
      ⟪Z,monomial s.regular.products (copies f n)⟫) ⟪Z,packet s c f hf⟫ := by
  let A := Level.value (c/gain Q) f
  let F (n : ℕ) (ω : Field 2) := Z ω * ((n.factorial:ℝ)⁻¹ * A ω^n)
  let B (n : ℕ) (ω : Field 2) := |Z ω| * ((n.factorial:ℝ)⁻¹ * |A ω|^n)
  have hh (ω : Field 2) : HasSum (fun n => B n ω) (|Z ω| * exp |A ω|) :=
    (Multiplier.real_series |A ω|).mul_left |Z ω|
  have he : MemLp (fun ω => exp |A ω|) 2 μ := by
    let g := (c/gain Q) • componentTest (N := 2) 0 f
    have hg : HasCompactSupport ⇑g :=
      (component_compact 0 hf).smul_left (f := fun _ => c/gain Q)
    exact (memLp_exp s.regular hg).ae_eq (.of_forall fun ω => by
      unfold g
      rw [map_smul]
      rfl)
  have hi : Integrable (fun ω => ∑' n, B n ω) μ :=
    ((Lp.memLp Z).abs.integrable_mul he).congr (.of_forall fun ω => (hh ω).tsum_eq.symm)
  have ht : HasSum (fun n => ∫ ω, F n ω ∂μ) (∫ ω, Z ω * exp (A ω) ∂μ) := by
    refine hasSum_integral_of_dominated_convergence B ?_ ?_ (.of_forall fun ω =>
      (hh ω).summable) hi (.of_forall fun ω => (Multiplier.real_series (A ω)).mul_left _)
    · exact fun n => (Lp.aestronglyMeasurable Z).mul (aestronglyMeasurable_const.mul
        ((value_measurable _ _).aestronglyMeasurable.pow n))
    intro n
    refine .of_forall fun ω => le_of_eq ?_
    simp only [F,B,Real.norm_eq_abs,abs_mul,abs_inv,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ))]
  have hr : ⟪Z,packet s c f hf⟫ = ∫ ω, Z ω * exp (A ω) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [packet_ae s c f hf] with ω hω
    rw [Real.inner_apply,hω,mul_comm]
  rw [hr]
  refine ht.congr_fun fun n => ?_
  rw [L2.inner_def,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [copies_ae s f n] with ω hω
  rw [Real.inner_apply,hω]
  change _ = Z ω * ((n.factorial:ℝ)⁻¹ * ((c/gain Q) * ω (componentTest 0 f))^n)
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
