module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Remainder

/-! Choose the small frequency before any reader is chosen. The norm of the reference row stays uniformly positive at each such frequency. -/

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

variable {G : Reference.Source} {X Y : Sphere.Row}
    {A : Type} [Fintype A] {U V W : Reader (A × Tag.Bits)}
    {ρ : Group3 →* Equiv.Perm A} {i j : Fin 2}
    {p a b : ℝ} {s : Data Q K Δ} {hg : Reference.Generates G Q}
    {ho : Interaction.OrthogonalLaw Q} [FiniteDimensional ℝ (layer K Δ p)]

variable {e : Tag.Gain} {ψ : RealTest} {ξ c C : ℝ}

theorem threshold (hc : 0 < c) (hC : 0 < C) :
    ∃ ξ₀ > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) ξ₀, 4*ξ^2*C ≤ (c/2)^2 := by
  have ht := Real.sqrt_pos_of_pos hC
  refine ⟨c/(4*Real.sqrt C),by positivity,fun ξ hξ => ?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hξ.1.le hξ.2 2) (by norm_num : (0:ℝ) ≤ 4)) hC.le).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hC.le]
  ring

theorem magnitude (s : Data Q K Δ) (hg : Reference.Generates G Q)
    (h : Marker e ψ ξ W) (hψ : (Sphere.magnetic ψ).localCell)
    (hc : 0 < c) (hξ : 0 < ξ) (ht : 4*ξ^2*C ≤ (c/2)^2)
    (hC : fourth Q ψ ≤ C) (hb : c ≤ size K Δ p hψ) :
    (e.val*ξ*(c/2))^2 ≤ ‖mark s hg p (h.signal hψ 0)‖^2 := by
  have he := e.pos
  let x := mark s hg p (h.signal hψ 0)
  let y := (e.val*ξ) • Rank.whole K Δ p (image K Δ hψ)
  have hy : e.val*ξ*c ≤ ‖y‖ := by
    unfold y
    rw [norm_smul_of_nonneg (mul_pos he hξ).le]
    exact mul_le_mul_of_nonneg_left hb (mul_pos he hξ).le
  have hx : ‖x-y‖ ≤ e.val*ξ*(c/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (mark_error (p := p) s hg h hψ).trans
      ((mul_le_mul_of_nonneg_left hC (by positivity : (0:ℝ) ≤ 4*e.val^2*ξ^4)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (e.val*ξ))]
  rw [norm_sub_rev] at hx
  apply pow_le_pow_left₀ (by positivity)
  change _ ≤ ‖x‖
  linarith only [hy,hx,norm_sub_norm_le y x]

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
