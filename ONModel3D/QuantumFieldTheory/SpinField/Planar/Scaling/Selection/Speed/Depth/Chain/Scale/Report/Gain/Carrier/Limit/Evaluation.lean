module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Sensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
import Mathlib.Tactic.Ring

/-! Express an actual finite log error as an integral of Hilbert
vectors under the original spatial law. -/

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

theorem stage_bound (hκ : 0 < κ) (hp : Lower p κ) (hm : m ≤ N) (F : Word A n → ℝ) :
    ∀ᵐ z ∂p.toMeasure,
      |(inside_stage p m N - (Hilbert.tests p).expand (box n) F : Hilbert p) z| ≤
        (box m).card * |log κ| + ∑ y, |F y| := by
  filter_upwards [Lp.coeFn_sub (inside_stage p m N) ((Hilbert.tests p).expand (box n) F),
    Meet.Terminal.evaluate_word p (box N) (fun x => log (inside p (box N) (box m) x)),
    Meet.Terminal.evaluate_word p (box n) F] with z hz ha hb
  rw [hz,Pi.sub_apply,inside_stage,ha,hb]
  refine (abs_sub _ _).trans (add_le_add ?_
    (single_le_sum (f := fun y => |F y|) (fun _ _ => abs_nonneg _) (mem_univ _)))
  obtain ⟨hl,hu⟩ := log_inside hκ hp (box_subset hm) ((box N).restrict z)
  exact abs_le.mpr ⟨hl,hu.trans (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))⟩

theorem stage_moment (hp : ∀ B x, 0 < entries p B x) (hn : n ≤ N)
    (F : Word A n → ℝ) (G : (↥(box N \ box m) → A) → ℝ) (χ : ℝ → ℝ) (k : ℕ) :
    (table p hp (box N)).mean (fun x =>
      |log (entries p (box N) x) - F (project (box_subset hn) x) -
        (χ (G (project sdiff_subset x)) +
          log (entries p (box N \ box m) (project sdiff_subset x)))|^k) =
      ∫ z, |(inside_stage p m N - (Hilbert.tests p).expand (box n) F : Hilbert p) z -
        χ (((Hilbert.tests p).expand (box N \ box m) G) z)|^k ∂p.toMeasure := by
  let f := fun x => |log (entries p (box N) x) - F (project (box_subset hn) x) -
    (χ (G (project sdiff_subset x)) + log (entries p (box N \ box m) (project sdiff_subset x)))|^k
  refine (Meet.Bulk.cylinder p f).symm.trans (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub (inside_stage p m N) ((Hilbert.tests p).expand (box n) F),
    Meet.Terminal.evaluate_word p (box N) (fun x => log (inside p (box N) (box m) x)),
    Meet.Terminal.evaluate_word p (box n) F,
    Meet.Terminal.evaluate_word p (box N \ box m) G] with z hz ha hb hg
  rw [hz,Pi.sub_apply,inside_stage,ha,hb,hg]
  change |log (entries p (box N) ((box N).restrict z)) - F ((box n).restrict z) -
      (χ (G ((box N \ box m).restrict z)) +
        log (entries p (box N \ box m) ((box N \ box m).restrict z)))|^k =
      |log (inside p (box N) (box m) ((box N).restrict z)) - F ((box n).restrict z) -
        χ (G ((box N \ box m).restrict z))|^k
  rw [inside, Real.log_div (hp _ _).ne' (hp _ _).ne']
  congr 2
  change _ = log (entries p (box N) ((box N).restrict z)) -
    log (entries p (box N \ box m) ((box N \ box m).restrict z)) - _ - _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
