module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Force
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Identify the fourth-degree secant label from its reading on one
remote plane, where the tangential translation has a strong derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter Critical NonGaussian Stress.Fixed
open Peak.Wall.Width (Reading output output_injective)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Selection.Threshold (Fiber)
open WallFilter.Shift (Sliding tangent self_ratio)
open UniqueCFT.Geometry.Wedge (Translation Flow Motion Point)
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Diamond.Domain (TubeAxis)
open UniqueCFT.Entropy.Pressure (heat)
open Axis.Dilation (Continues along)
open WallFilter.Cone (Direction)
open WallFilter.Action (horizontal)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : Ultrafilter ℕ} {N m : ℕ → ℕ} {X : ℕ → Observable} {k : Fin 3}
    {P : Fiber} [CompleteSpace P.E] {C : Frame P (u : Filter ℕ)} {j : P.E →ₗᵢ[ℝ] H}
    {M : Translation H} {x y : H} {J : Conjugation H} {l : Flow (Motion H)}
    {v w : Point} {A B D : TubeAxis H}

theorem identify (ht : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (hx : PowerPrice u N X 3) (hs : Sliding C N j M) (hk : k ≠ 2)
    (hm : ∀ i, 0 < m i) (hl : Tendsto (fun i => (m i:ℝ)/N i) u (𝓝 0))
    (ho : Label C N j J l (heat D) X 3 x)
    (hy : Label C N j J l (heat D) (secant N m X k) 4 y)
    (ha : Continues A (along M v)) (hb : Continues B (along M w))
    (hv : v-w = plane (tangent k)) (h : Direction J l (heat D) (heat A) (heat B)) :
    y = (horizontal h).up x := by
  obtain ⟨B,hB,hp⟩ := hx
  have he : Priced ↑u N X B := by
    simpa only [one_mul,Nat.floor_natCast,one_pow,div_one] using hp 1 one_pos
  have h₀ : 0 < (12:ℝ) := by norm_num
  have h₁ : 11 < (12:ℝ) := by norm_num
  have hd := atWall_deriv ha hb h ho.mem_layer h₀
  rw [hv] at hd
  have hr := WallFilter.Shift.read ht hn h₁ (self_ratio hn) hB he hs hk (ho.read _ h₀) hd
  have hsec := secant_plane ht hn hm hl he hB hk h₁ hr
  have heq := (hy.read _ h₀).unique hsec hn h₀
  exact (smul_right_injective H (by norm_num : (((12:ℝ)^4)⁻¹) ≠ 0))
    (output_injective h.heats _ heq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
