module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Estimate

/-! Compare the two normalized tests at the final time.
The only change is a translation of the outer source cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Boundary

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

variable {E B J K D₀ E₀ M n : ℝ} {L a : Point 2 → ℝ} {p : Band.Chart}

variable {m G J₀ : ℝ}

def delay (B E R G J₀ J : ℝ) :=
  shellCost B E (J₀*E) * R^(-(1/4:ℝ)) * (G*J)

namespace Active

theorem at_cut (g : Active p E h x) (hb : Optics.Constants F.ν B) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : Shell w E) :
    Adjustment.probe F w.u (Carry.subtraction F w (shiftTime p.t p.s x))
      (Single.window w (Spatial.center p.t p.s x p.u))
      (lengthLog p.t p.s x p.u) (Source.Lattice.direction p.t p.s h x p.u) =
      Spatial.row F w p.t p.s h x p.u := by
  let L := lengthLog p.t p.s x p.u
  let c := Spatial.center p.t p.s x p.u
  let W := Single.window w c
  let a := Source.Lattice.direction p.t p.s h x p.u
  let A := Carry.subtraction F w (shiftTime p.t p.s x)
  have hc : ‖c‖ ≤ E := g.at_source.center
  have hW : Continuous W := (cut_smooth w.f).continuous.comp (continuous_id.add continuous_const)
  have hK : HasCompactSupport W := (cut_compact hw.pos).comp_homeomorph (Homeomorph.addRight c)
  have hl : Continuous L := (Source.Lattice.length_smooth p.t p.pos.le x p.u).continuous
  have ha : Continuous a := (direction_smooth p.t p.s x p.u g.width.1 g.pole).continuous
  have hf := Source.Insertion.source_curve hb.free hW hK hl ha
  have ht : Cross.Prepared F w.u A (F.source W L) := by
    simpa only [zero_smul,add_zero] using Cross.Prepared.of_curve hf hρ hA
      (Carry.subtraction_bounded hρ w (shiftTime p.t p.s x)) w.u
  have hi := Source.Insertion.drive_integrable hb.free hW hK hl ha
  have he : Cross.center F w.u A (F.source W L) = F.insert w.u 0 (F.source W L) L := by
    simpa only [Source.Lattice.along,zero_smul,add_zero] using g.translated F hw.room hc 0
  exact (ht.first hi).2.trans (integral_congr_ae (.of_forall fun y =>
    Carry.density_eq (w := w) he a y))

theorem translation (g : Active p (exp m) h x) (hb : Optics.Constants F.ν B)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hw : Shell w (exp m))
    (hk : 1 ≤ K) (hc : Controlled K) (hG : 0 ≤ G) (hg : Separated F w p.s m G)
    (hj : 1 ≤ J₀) (ht : ∀ t ∈ Icc (0:ℝ) 1, |deriv smoothTransition t| ≤ J₀) :
    |Spatial.row F w p.t p.s h x p.u - Carry.test F w p.t p.s h x p.u| ≤
      delay B (exp m) w.f G J₀ (cost K (exp m) h) := by
  rw [← g.at_cut hb hρ hA hw]
  refine Adjustment.translation hb.free hρ hA (Carry.subtraction_bounded hρ w _) hw.pos
    (Source.Lattice.length_smooth p.t p.pos.le x p.u).continuous
    (direction_smooth p.t p.s x p.u g.width.1 g.pole).continuous
    (C := G*cost K (exp m) h) ?_ ?_
  · intro t _ y hy
    have hd := (Adjustment.offset_bound _ t).trans g.at_source.center
    obtain ⟨ha,hb',he⟩ := g.away (y := y) (V := Adjustment.velocity _ t) hw hd
      (left_ne_zero_of_mul hy)
    exact ⟨ha,he,g.effect hw.room hd hg hb' hk hc⟩
  exact fun t hu => mul_le_mul_of_nonneg_right
    (g.translated_price hb hw g.at_source.center hj (ht t hu))
    (mul_nonneg hG (zero_le_one.trans (g.cost_ge hk)))

end Active

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
