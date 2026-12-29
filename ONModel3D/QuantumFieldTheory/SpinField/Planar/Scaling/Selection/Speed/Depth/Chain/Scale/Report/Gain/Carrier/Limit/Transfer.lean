module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
import Mathlib.Tactic.Positivity

/-! Only Hilbert convergence is needed for the large-box exterior
approximants. The clipping level may depend on the fixed inner box
and is chosen before sending the large box to infinity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Filter MeasureTheory NonGaussian Reference
open Critical.Cut (box_subset)
open Meet.Reading (project positive Hilbert)
open Meet.Taylor (loss table)
open Recovery.Letter (Word)
open Real (log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ : ℝ} {m n N k : ℕ}

open Network.Eliminate.Origin.Point.Trim (clip)

theorem stage_transfer (hκ : 0 < κ) (hp : Lower p κ) {L X : Hilbert p}
    (hL : Tendsto (inside_stage p m) atTop (𝓝 L))
    (G : ∀ N, (↥(box N \ box m) → A) → ℝ)
    (hG : Tendsto (fun N => (Hilbert.tests p).expand (box N \ box m) (G N)) atTop (𝓝 (L-X)))
    (F : Word A n → ℝ) {E : ℝ}
    (hi : Integrable (fun z => |X z - F ((box n).restrict z)|^k) p.toMeasure)
    (he : (∫ z, |X z - F ((box n).restrict z)|^k ∂p.toMeasure) < E) :
    ∀ᶠ N in atTop, ∀ hn : n ≤ N, ∃ g : (↥(box N \ box m) → A) → ℝ,
      (table p (positive hp hκ) (box N)).mean (fun x =>
        |log (entries p (box N) x) - F (project (box_subset hn) x) - g (project sdiff_subset x)|^k)
        ≤ E := by
  let T : ℝ := (box m).card * |log κ| + ∑ y, |F y|
  have hT : 0 ≤ T := by unfold T; positivity
  let H := (Hilbert.tests p).expand (box n) F
  let U := fun N => inside_stage p m N - H
  let V := fun N => (Hilbert.tests p).expand (box N \ box m) (G N)
  let R := fun z => |(L-H : Hilbert p) z - (L-X : Hilbert p) z|^k
  have hR : R =ᵐ[p.toMeasure] fun z => |X z - F ((box n).restrict z)|^k := by
    filter_upwards [Lp.coeFn_sub L H,Lp.coeFn_sub L X,Meet.Terminal.evaluate_word p (box n) F]
      with z hu hv hw
    unfold R
    rw [hu,hv,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_left]
    exact congrArg (fun t => |X z-t|^k) hw
  have hU : Tendsto U atTop (𝓝 (L-H)) := hL.sub_const H
  have hdiff : Tendsto (fun N => ‖U N - (L-H)‖ + ‖V N - (L-X)‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,add_zero] using
      ((hU.sub_const (L-H)).norm.add (hG.sub_const (L-X)).norm)
  let e := ∫ z, R z ∂p.toMeasure
  have he' : e < E := (integral_congr_ae hR).trans_lt he
  let a := (k:ℝ)*(2*T)^(k-1)
  have hclose : Tendsto (fun N => e + a*(‖U N - (L-H)‖ + ‖V N - (L-X)‖)) atTop (𝓝 e) := by
    simpa only [mul_zero,add_zero] using (hdiff.const_mul a).const_add e
  filter_upwards [hclose.eventually_le_const he',eventually_ge_atTop m] with N hN hm hn
  refine ⟨fun y => clip T (G N y) + log (entries p (box N \ box m) y),?_⟩
  rw [stage_moment (positive hp hκ) hn F (G N) (clip T) k]
  exact (clip_limit_lp (U N) (V N) (L-H) (L-X) hT k (stage_bound hκ hp hm F)
    (hi.congr hR.symm)).trans hN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
