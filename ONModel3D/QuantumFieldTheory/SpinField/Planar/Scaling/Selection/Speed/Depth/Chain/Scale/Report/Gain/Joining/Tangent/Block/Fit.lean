module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Precise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common reference with small quadratic error suffices for the
shape comparison at fixed magnetic stencil and arbitrarily large width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Block

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

open Selection.Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Sphere (Row)
open Normalize (Slot)
open UniqueCFT.Report (Law)

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {μ : FieldLaw 2} {Δ ζ lo M ξ τ : ℝ} {ψ : RealTest}

def Fit (μ : FieldLaw 2) (X Y : Field 2 → Slot I J → ℝ) (lo hi M E ξ t D V τ : ℝ) : Prop :=
  ∃ a ∈ Set.Icc lo hi, ∃ b ∈ Set.Icc lo hi, (a-b)^2 ≤ M * E ∧
    Bound μ (fun ω => X ω - (a/b) • Y ω) (ξ * E) ∧
    ∃ Z : Field 2 → Slot I J → ℝ, Integrable (fun ω => Normalize.power (Z ω)) μ.toMeasure ∧
      (∫ ω, Normalize.power (Z ω) ∂μ.toMeasure) ≤ D ∧
      Integrable (fun ω => ‖Z ω‖^4) μ.toMeasure ∧ (∫ ω, ‖Z ω‖^4 ∂μ.toMeasure) ≤ V ∧
      Integrable (fun ω => (Normalize.energy (Z ω)-1)^2) μ.toMeasure ∧
      (∫ ω, (Normalize.energy (Z ω)-1)^2 ∂μ.toMeasure) ≤ (t^2)^2 ∧
      Bound μ (fun ω => b⁻¹ • Y ω - Z ω) τ

omit [Fintype I] [Fintype J] in
theorem measurable_signal (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ)
    (z : ℝ) (P : Reader (A × Tag.Bits)) : Measurable (signal ψ f g m z P) := by
  apply Measurable.of_eval
  intro d
  refine Finset.measurable_sum _ fun i _ => Measurable.const_mul (Measurable.const_mul ?_ _) _
  exact Finset.measurable_sum _ fun b _ =>
    ((P.measurable b).comp (Meet.Restart.measurable_shift i)).mul_const _

set_option maxHeartbeats 1200000 in
theorem fit (hζ : 0 < ζ) (hl : 0 ≤ Δ+ζ) (hu : Δ+ζ ≤ 1)
    (hlo : 0 < lo) (hi : ℝ) (hM : 0 ≤ M) (hξ : 0 < ξ) (ht : 0 < τ)
    {b₀ : ℝ} (hb₀ : 0 < b₀) (b₁ : ℝ) (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) :
    ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
      ∀ {μ : FieldLaw 2} {h δ D t V : ℝ} {U : Reader (A × Tag.Bits)}
        {φ : Group3 →* Equiv.Perm (A × Tag.Bits)},
        Stress.ConformalLaw μ h → Sphere.Positive μ h →
        Profile μ h (Δ+ζ) φ U δ lo hi M → Precise μ ψ f g m z t D U b₀ b₁ V τ →
        ∀ P Q, FiniteReadout φ P → FiniteReadout φ Q → Near μ U δ P → Near μ U δ Q →
        Fit μ (signal ψ f g m z P) (signal ψ f g m z Q) (lo*b₀) (hi*b₁) (b₁^2*M)
          (∫ ω, Variation (signed P Q) ω ^ 2 ∂μ.toMeasure) ξ t D V τ := by
  let n := (Fintype.card (Slot (Option I × Fin 2) J):ℝ)
  have hn : 0 < n+1 := by unfold n; positivity
  let η := (lo*b₀)^2 * (τ/4)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [entries (A := A) hζ hl hu hlo hi hM (div_pos hξ hn)
    (div_pos hη hn) ψ f g] with m hm
  intro z μ h δ D t V U φ hc hp hpr hr P Q hP hQ h₁ h₂
  obtain ⟨x,hx,y,hy,he,ha⟩ := hm hc hp hpr P Q hP hQ h₁ h₂
  obtain ⟨b,hb,Z,hZ,hp₁,hp₂,hv₁,hv₂,he₁,he₂,hd,hd'⟩ := hr
  have allowance {u : ℝ} (hu : 0 < u) : n * (u/(n+1)) ≤ u :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (div_pos hu hn).le).trans_eq (mul_div_cancel₀ _ hn.ne')
  have hpos := hb₀.trans_le hb.1
  have hlow : lo*b₀ ≤ y*b := mul_le_mul hy.1 hb.1 hb₀.le (hlo.trans_le hy.1).le
  have hhi := (hlo.trans_le hx.1).le.trans hx.2
  refine ⟨x*b,⟨mul_le_mul hx.1 hb.1 hb₀.le (hlo.trans_le hx.1).le,
    mul_le_mul hx.2 hb.2 hpos.le hhi⟩,y*b,⟨hlow,mul_le_mul hy.2 hb.2 hpos.le hhi⟩,?_,?_,
    Z,hp₁,hp₂,hv₁,hv₂,he₁,he₂,?_⟩
  · rw [← sub_mul,mul_pow,mul_comm _ (b^2),mul_assoc (b₁^2)]
    exact mul_le_mul (pow_le_pow_left₀ hpos.le hb.2 _) he (sq_nonneg _) (sq_nonneg _)
  · rw [mul_div_mul_right _ _ hpos.ne']
    refine vector (fun d => (ha d).1) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (allowance hξ) (integral_nonneg fun _ => sq_nonneg _)
  refine align (X := fun ω => b⁻¹ • signal ψ f g m z U ω)
    (mul_pos hlo hb₀) hlow (measurable_signal ..) hZ ?_ ⟨hd,hd'⟩
  simp only [smul_smul,mul_inv_cancel_right₀ hpos.ne']
  exact vector (fun d => (ha d).2) (allowance hη)

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
