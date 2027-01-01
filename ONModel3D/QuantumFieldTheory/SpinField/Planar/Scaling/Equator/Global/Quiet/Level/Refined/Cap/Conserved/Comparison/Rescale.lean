module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Comparison.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Divide by the two equal high-energy factors only after an exact
translation at infinity. The residual is integrable against a fixed ring test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space Eigen Band Lowest BoundedOrbit flow)
open Stress.Multiple.Expansion.Window
open Stress.Visible.Spin (Family)
open scoped Topology InnerProductSpace

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {K : Kernel 2} {μ : FieldLaw 2} {Δ p d : ℝ}
    {A : Table ι} {B : Table κ} {C : Table τ} {r : Spacing}
    {x y : Point 2}
local notation "G₀" => magneticExtension K
variable {u v : Space (magneticExtension K) Δ}

open Stress.Multiple.Expansion.Window.Table (ringRegion ring_limit slice finite)

def factor (d : ℝ) (r : Spacing) := r.val^(6-2*d)

def common (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) (r : Spacing)
    (A : Table ι) (B : Table κ) (v : Space G Δ) (x : Point 2) :=
  factor d r * (scale d r * slice G Δ r A B v x)

theorem integrated {M : ℝ} {α : Point 2 → ℝ} {U V : Spacing → Point 2 → ℝ}
    (hp : 2*d+3 < p) (hα : Continuous α) (hs : tsupport α ⊆ ringRegion)
    (h : ∀ {r : Spacing}, r.val ≤ 1/32 → ∀ x ∈ ringRegion,
      |U r x - V r x| ≤ r.val^(p-9) * M) :
    Tendsto (fun r => ∫ x, α x * (factor d r * U r x - factor d r * V r x))
      atBot (𝓝 0) := by
  refine ring_limit (M := M) (p := p + 6 - 2*d) (by linarith only [hp]) hα hs ?_
  intro r hr x hx
  rw [← mul_sub,abs_mul,factor,abs_of_pos (Real.rpow_pos_of_pos r.property _)]
  refine (mul_le_mul_of_nonneg_left (h hr x hx)
    (Real.rpow_nonneg r.property.le (6-2*d))).trans_eq ?_
  rw [← mul_assoc,← Real.rpow_add r.property]
  ring_nf

theorem common_integrable {α : Point 2 → ℝ} (hl : MagneticLaw μ K Δ)
    (ha : A.valid) (hb : B.valid) (hr : r.val ≤ 1/32)
    (hα : Continuous α) (hs : tsupport α ⊆ ringRegion) (d : ℝ) (v : Space G₀ Δ) :
    Integrable (fun x => α x * common G₀ Δ d r A B v x) := by
  refine (((Table.slice_integrable hl ha hb hr hα hs v).const_mul (scale d r)).const_mul
    (factor d r)).congr (.of_forall fun x => ?_)
  dsimp only [common]
  ring

theorem factor_eq (d : ℝ) (r : Spacing) : factor d r = r.val^(3-d) * r.val^(3-d) := by
  rw [← Real.rpow_add r.property,show 3-d+(3-d) = 6-2*d by ring]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison
end
