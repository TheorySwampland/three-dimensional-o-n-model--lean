module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the sample exponent only in the outer projection. The annulus and small wall errors already meet the inverse cube estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open MeasureTheory Real Set Stress.Fixed NonGaussian
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Selection.Observation.Estimate.Single (spin)

open Source
open Source.Representation.Wall
open Source.Expansion (Schedule)
open Equator.Quiet.Profile.Insertion.Frame (RadiusBound)
open Equator.Quiet.Profile.Count (inner)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}
    {F : Frame} {S : Schedule F.ν B} {n : ℕ} {a l q x r : ℝ}
    {f ω : Point 2 → ℝ} {z : Site}


variable {J C E : ℝ} {p : Point 2}


namespace Cube

def joined (S : Schedule ν B) (E : ℝ) :=
  S.P.A * scalar S * (S.P.A * (Source.Representation.Wall.magnetic S.T * (μ S.T)^(-(3/4:ℝ)))) * passage S +
    cost S.P S.T width * (64^4 * S.C * E)

theorem join (h : Source.Representation.Wall.Room F S n l r) (hl : F.Ready S.P l)
    (h₀ : Cloud.Slice F S.C a q x l) (hq : q ≤ 1/4) (he' : r^(-q) ≤ E)
    (hf : PositiveSource f B) (hz : ‖F.position z‖ = r) :
    Paid (F.region 0 width) (F.site f) (model F (μ S.T*r) z f)
      (joined S E * a * r^(-(3:ℝ))) := by
  have hu := (h.le.trans h.within).trans h.mem.2
  have c := h₀.chain S.T _ ⟨h.aperture,hu⟩ _ ⟨le_rfl,by linarith only [h.lower]⟩
  have hp := hl.extend h.aperture h.thin
  have hm : 8*(S.T.margin*r) ≤ 1 := by linarith only [h.upper,width_small]
  have he : 8*(μ S.T*r) ≤ r := by
    have hg := h.le
    unfold δ at hg
    linarith only [hg,h.pos]
  have hj := hp.paid_join hm hf c.prepared.scalar.bounded F.bare_bounded
    c.prepared.inner_scalar (F.bare_support _) z (he.trans_eq hz.symm)
    (by linarith only [he,hz,S.T.margin_mul h.pos.le,h.pos])
  rw [shift_zero] at hj
  have hh := (((h.scalar hl h₀ hq hf).2.mul (h.bare hl) h.pos).mul h.expense h.pos).weaken
    h.mem (by norm_num : -(3:ℝ) ≤ -(3+1/4) + -(3/4) + 9/4)
  have cr := h₀.chain S.T r ⟨h.aperture.trans (h.le.trans h.within),h.mem.2⟩ r
    ⟨le_rfl,by linarith only [h.pos]⟩
  have hn := hp.extend ((h.le.trans h.within).trans h.order) hm
  have ht := outer S.T h.large hz cr.prepared.scalar cr.prepared.inner_scalar hn h.upper
    width_small hf
  have hk : RadiusBound r (64^4*S.C*E*a) (-(3:ℝ))
      (prediction F.A (inner (exp F.t) r)) := by
    have hp : RadiusBound r (64^4*S.C*a) (-(3+q))
        (prediction F.A (inner (exp F.t) r)) := by
      have cp := h₀.chain S.T (1*r) ⟨by simpa using h.aperture.trans (h.le.trans h.within),
        by simpa using h.mem.2⟩ (1*r) ⟨le_rfl,by linarith only [h.pos]⟩
      simpa only [one_mul,one_rpow,mul_one] using
        cp.scalar_bound h.mem (show (1:ℝ) ∈ Ioc 0 1 from ⟨one_pos,le_rfl⟩) (le_refl q)
    refine ⟨hp.nonneg,hp.le.trans ?_⟩
    rw [show -(3+q) = -q + -(3:ℝ) by ring,rpow_add h.pos,← mul_assoc,mul_right_comm _ a]
    have hcpos := cr.cost
    have hapos := h₀.size
    have hrpos := h.pos
    gcongr
  have hb := hh.add (hk.left (cost_pos S.P S.T width_pos).le)
  have hy := (hj.extend (F.region_mono 0 h.upper)).apply ht
  rw [model,mask,shift_zero]
  exact hy.mono (hb.le.trans_eq (by unfold joined; ring))


end Cube

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
