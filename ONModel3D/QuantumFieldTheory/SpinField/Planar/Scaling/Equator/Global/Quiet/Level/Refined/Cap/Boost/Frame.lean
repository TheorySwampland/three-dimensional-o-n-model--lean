module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Frame

/-! Covariance on open regions and the reciprocal wedge action
transfer the inversion law from a horizontal section to any rotated
and boosted section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open Rigid.Special.Axis.Dilation (Space Speed core unit)
open Thermal.Dose.Transport.Physical (inversion scaling clock turn disk)
open UniqueCFT.Geometry.Wedge (Motion Point Translation conjugate conjugate_mul conjugate_inv
  conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Real (exp log)
open scoped Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {U W : Motion H} {J : Conjugation H} {p q x y : Point}
    {u w σ t r : ℝ} {z : ℂ}

open UniqueCFT.Geometry.Wedge (boost continuous_boost)
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Cap (rotate)
open Rigid.Special.Axis.Turn (isOpen_boost_image)
open Rigid.Special.WallFilter.Cone (turn_flip wedge_flip wedge_preserved)
open Corner (Circles)

variable (K : Kinematics G) (S : Space G T V)

theorem rotate_carries (a : ℝ) (p : Point) (S : Space G T V) :
    Carries G (conjugate (V a)) p (rotate a p) :=
  Carries.covariant (rotate a).continuous (S.turn a).image p

theorem boost_carries (hr : 0 < r) (p : Point) (K : Kinematics G) :
    Carries G (conjugate (boostAt G.vacuum (G.net.cut 0) r)) p (boost r p) :=
  Carries.covariant (continuous_boost _) (K.boost_image _ hr) p

include K S

local notation "B" => boostAt G.vacuum (G.net.cut 0)

private theorem reverse_frame (hr : 0 < r) (a : ℝ) (p : Point) :
    Carries G (conjugate (B r * V a)⁻¹) (boost r (rotate a p)) p := by
  intro O ho hp
  have hv := (S.turn a).open_map _ ho
  refine ⟨_,isOpen_boost_image hr hv,⟨_,⟨p,hp,rfl⟩,rfl⟩,?_⟩
  have he : conjugate (B r * V a) (G.net.alg O) =
      G.net.alg (boost r '' (rotate a '' O)) := by
    rw [conjugate_mul,(S.turn a).image _ ho,K.boost_image _ hr _ hv]
  rw [← he,conjugate_inv]

theorem section_inversion (h : Speed G T) (hc : Circles G)
    {a : ℝ} (hr : 0 < r) (hz : z ≠ 0)
    (hin : boost r (rotate a p) = plane z)
    (hout : boost r⁻¹ (rotate a q) = plane (Corner.flip z)) :
    Carries G (inversion h).image p q := by
  have hx := (boost_carries hr (rotate a p) K).mul (rotate_carries a p S)
  have hy := reverse_frame K S (inv_pos.mpr hr) a q
  rw [hin] at hx
  rw [hout] at hy
  refine Carries.reframe (fun v => ?_) hx (horizontal h hc hz) hy
  change (inversion h).act (B r (V a v)) = B r⁻¹ (V a ((inversion h).act v))
  rw [← wedge_flip h (wedge_preserved h hc),turn_flip S h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
