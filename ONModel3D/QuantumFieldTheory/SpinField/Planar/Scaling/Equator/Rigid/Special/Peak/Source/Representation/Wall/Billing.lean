module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Join the uniform endpoint prices with the displaced probe on the actual observation site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall

open MeasureTheory Real Set Stress.Fixed NonGaussian
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Selection.Observation.Estimate.Single (spin)

open Equator.Quiet.Profile.Transport
open Expansion (Schedule)
open Source.Lattice (siteAt)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ} {F : Frame}
    {J C a l q x c R : ℝ} {n m N : ℕ} {f ω : Point 2 → ℝ} {p : Point 2} {w : Site}

theorem billing {S : Schedule ν B} (he : F.ν = ν)
    (hm : Mesh F (he.symm ▸ S) n m l c)
    (h₀ : Cloud.Slice F S.C a q x l) (hq : q ≤ S.σ/2) (hq' : q ≤ 1/4)
    (hp : Shield.Packing J n) (hv : Gradient.Value ν B C m)
    (hs : Shield.Separation S.N N) (hn : (N:ℝ) ≤ width*exp F.t) (ht : 1 ≤ width*exp F.t)
    (hf : PositiveSource f B) (hh : ∀ {σ b}, σ ≤ 1 → 34*b ≤ 1 → Cloud.Regular f 0 σ S.H b)
    (hc : |F.correction 1 0 ω/a| ≤ S.D)
    (hy : ∀ z, ‖F.position z‖ ≤ R →
      Paid (F.region z width) (F.site f) (Cloud.leg F a l z f ω) S.M)
    (hw : ‖F.position w‖ ∈ Icc 10000000 R) (hr : ‖p‖ ∈ Icc c (span S.T)) :
    |reading F a l w f ω p| ≤ quote S C J S.N S.M * ‖p‖^(-(13/4:ℝ)) := by
  subst ν
  have hb := hm.base
  have hd := Frame.pairing S.P.free hb.smooth hf.toCompactSource hf.nonneg hs hn ht
    (z := w) (by linarith only [hw.1,width_small])
  have ht' : F.Ready S.P (2*S.P.U*F.ρ) :=
    ⟨hb.time,hb.smooth,hb.fine,by linarith only [hb.radius,hb.smooth],
      by linarith only [hm.sensor,hb.small]⟩
  have ho := hm.offset p
  have hv' := Gradient.point_input ht' hv le_rfl hm.price ho
  obtain ⟨h,r⟩ := hm.locate hr
  have hl : 0 < c := by linarith only [hb.smooth,hm.size]
  exact h.quote hp hb h₀ hq hq' hf (h.regular hh) hc hv' (hm.sensor.trans h.aperture)
    ho rfl r (hl.trans_le hr.1) hd (hy 0 (by
      rw [Frame.position_zero,norm_zero]; linarith only [hw.1,hw.2])) (hy w hw.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
