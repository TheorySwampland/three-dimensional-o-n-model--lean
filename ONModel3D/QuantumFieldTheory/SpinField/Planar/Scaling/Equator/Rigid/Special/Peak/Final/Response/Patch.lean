module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Triple
import Mathlib.Tactic.Positivity

/-! A test direction may meet several disjoint windows. The budget
is required for any positive subdirection, so it survives blanking. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}

open Stress.Fixed
open Expansion (sensorPrice Family Posted Leg Mark)
open Price (Exponential Packing Hole bundle envelope mean)
open Source.Insertion (point_bounded)
open Equator.Quiet.Profile.Insertion (expense)

variable {U : Finset Site} {X Y : Observable}

structure Patch (F : Frame) {B : ℝ} (P : Pricing F.ν B) (f g : Point 2 → ℝ) (M : ℝ) : Prop where
  smooth : 0 < F.ρ
  base : PositiveSource f B
  direction : PositiveSource g B
  bounded : F.mass f ≤ M
  control : ∀ {a b : Point 2 → ℝ}, PositiveSource a B → PositiveSource b B → b ≤ g →
    ∀ {D : Finset Site}, F.CoversField b D →
      Exponential D (F.site a) (F.field b) (expense 1) P.C

theorem Window.patch (h : Window F P f g M) : Patch F P f g M := by
  refine ⟨h.smooth,h.base,h.direction,h.bounded,?_⟩
  intro a b ha hb hbg D hd
  obtain ⟨j,hj⟩ := h.close
  exact P.field.window rfl h.smooth ⟨one_pos,le_rfl⟩ h.large h.ready ha hb
    (fun x hx => hj x ((lt_of_le_of_ne (hb.nonneg x) (Ne.symm hx)).trans_le (hbg x)).ne') hd

namespace Patch
variable (h : Patch F P f g M)
include h

theorem blank (r : ℝ) (p : Site) : Patch F P (F.blank r p f) (F.blank r p g) M := by
  refine ⟨h.smooth,h.base.blank _ _ _,h.direction.blank _ _ _,?_,fun ha hb hk =>
    h.control ha hb (hk.trans (Frame.blank_le h.direction.nonneg F r p))⟩
  exact (Frame.mass_mono P.free h.smooth (h.base.blank F r p).toCompactSource
    h.base.toCompactSource (h.base.blank F r p).nonneg (Frame.blank_le h.base.nonneg F r p)).trans
    h.bounded

theorem raw_bound {I : Finset Site} (hp : Price.Paid I (F.site f) Y N) :
    |Expansion.raw F f Y| ≤ N*M := by
  have hm := zero_lt_one.trans_le (Frame.mass_one P.free h.smooth h.base.toCompactSource h.base.nonneg)
  have he := Frame.paid_mean P.free h.smooth h.base.toCompactSource h.base.nonneg hp
  change |Expansion.raw F f Y / F.mass f| ≤ N at he
  rw [abs_div,abs_of_pos hm,div_le_iff₀ hm] at he
  exact he.trans (mul_le_mul_of_nonneg_left h.bounded hp.nonneg)

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
