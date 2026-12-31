module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Signal
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Cost

/-! One fourth moment controls the discrepancy between the sine marker and its magnetic linearization at all smaller frequencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Reference
open Response.Block (Marks High Profile)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 Signed bits)
open Letter.Packet.Field.Annulus.Symmetry (Internal)
open Letter.Packet.Field (FiniteReadout Near)
open Meet.Restart.Tagged
open Low (layer)
open scoped Classical
open QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge (abs_sin_sub_le)

variable {G : Reference.Source} {X Y : Sphere.Row}
    {A : Type} [Fintype A] {U V W : Reader (A × Tag.Bits)}
    {ρ : Group3 →* Equiv.Perm A} {i j : Fin 2}
    {p a b : ℝ} {s : Data Q K Δ} {hg : Reference.Generates G Q}
    {ho : Interaction.OrthogonalLaw Q} [FiniteDimensional ℝ (layer K Δ p)]

variable {e : Tag.Gain} {ψ : RealTest} {ξ : ℝ}

theorem remainder_sq (e : Tag.Gain) (ξ x : ℝ) :
    (e.val * Real.sin (ξ*x) - e.val*ξ*x)^2 ≤ 4*e.val^2*ξ^4*x^4 := by
  rw [mul_assoc,← mul_sub,mul_pow]
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_sub_le (ξ*x)) 2
  rw [sq_abs] at he
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg e.val)).trans_eq ?_
  ring

theorem discrepancy (h : Marker e ψ ξ W) (hψ : (Sphere.magnetic ψ).localCell)
    (s : Data Q K Δ) :
    let F := Sphere.remainder (signal e ψ ξ 0) (Sphere.magnetic ψ) (e.val*ξ)
    Sphere.Row.pair Q F F ≤ 4*e.val^2*ξ^4*fourth Q ψ := by
  intro F
  have h₁ := (Response.Block.second (h.signal hψ 0) Q).1
  have h₂ : (Sphere.magnetic ψ).square Q := moment s ψ 2
  have hf : F.square Q := h₁.join h₂ 1 (-(e.val*ξ))
  rw [Sphere.Row.pair_self,fourth,← integral_const_mul]
  refine integral_mono hf ((moment s ψ 4).const_mul _) fun ω => ?_
  unfold F
  rw [Sphere.remainder_apply,signal_apply,Sphere.magnetic_apply]
  exact remainder_sq _ _ _

theorem mark_error (s : Data Q K Δ) (hg : Reference.Generates G Q)
    (h : Marker e ψ ξ W) (hψ : (Sphere.magnetic ψ).localCell) :
    ‖mark s hg p (h.signal hψ 0) - (e.val*ξ) •
      Rank.whole K Δ p (image K Δ hψ)‖^2 ≤ 4*e.val^2*ξ^4*fourth Q ψ := by
  have h₁ := (Response.Block.second (h.signal hψ 0) Q).1
  have h₂ : (Sphere.magnetic ψ).square Q := moment s ψ 2
  rw [mark,Rank.whole_eq inferInstance,← anchored_image s hg hψ h₂,← map_smul,← map_sub]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((layer K Δ p).norm_starProjection_apply_le _) 2).trans
    ((difference s hg _ _ h₁ h₂ (e.val*ξ)).trans (discrepancy h hψ s))

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
