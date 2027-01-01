module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-! The interval between the widths pays for both the cost of
the phase and one factor of the graph size. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

open Network.Flow (load expense Family)

variable {κ : Type} {F : Frame κ} {o : F.Tables} {α β : Wide} {δ : ℝ} {r : ℕ}

theorem damp_add (F : Frame κ) (u v δ : ℝ) (t : F.Tone) :
    F.damp (u+δ) v t = Real.exp (δ * F.size t) * F.damp u v t := by
  rw [Frame.damp,Frame.damp,mul_left_comm _ (F.size t),← Real.exp_add]
  congr 2
  ring

def lower (F : Frame κ) (r : ℕ) (h : α.val+δ < β.val)
    {a : Family × Fin r → ℝ} (ha : Measurable a)
    (hb : ∀ (t : F.Tone) i, |a (t.val.val,i)| ≤ Real.exp (δ * F.size t)) :
    Slots (Family × Fin r) →L[ℝ] Layers F.Tone r :=
  Flow.pullback (fun p : ℤ × (F.Tone × Fin r) => (α,p.1,p.2.1.val.val,p.2.2))
    (measurable_const.prodMk (measurable_fst.prodMk
      (((measurable_subtypeVal.comp measurable_subtypeVal).comp
        (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))))
    (fun p => a (p.2.1.val.val,p.2.2) * F.damp α.val β.val p.2.1)
    ((ha.comp (((measurable_subtypeVal.comp measurable_subtypeVal).comp
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))).mul
        ((F.measurable_damp _ _).comp (measurable_fst.comp measurable_snd)))
    (one_div_pos.mpr (sub_pos.mpr h)).le fun p => by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _)).trans ?_
      have h₀ := F.damp_bound h p.2.1
      rw [damp_add,abs_mul,abs_of_pos (Real.exp_pos _)] at h₀
      exact h₀

theorem load_damp (F : Frame κ) (u v : ℝ) (t : F.Tone) :
    load F.ratio.val F.cost v t.val.val * F.damp u v t =
      load F.ratio.val F.cost u t.val.val * F.size t := by
  rw [Frame.damp,mul_comm (F.size t),← mul_assoc,F.load_tone]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! The analytic decomposition of the response symbol supplies
the scalar layers of the physical insertion at the selected width. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

open Network.Flow (load expense Family)

variable {κ : Type} {F : Frame κ} {o : F.Tables} {α β : Wide} {δ : ℝ} {r : ℕ}

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {N : Flow.Tuning κ} {V : Family → ℝ} {s : F.Solvable ι N r o V}

theorem response_level (s : F.Solvable ι N r o V) (α : Wide) (t : F.Tone) (i : Fin r) :
    s.response.weight.level α (t.val.val,i) =
      load F.ratio.val F.cost α.val t.val.val * F.size t := by
  change (_ * expense F.ratio.val t.val.val.2) * Real.exp
    (α.val * expense F.ratio.val t.val.val.2) = _
  unfold load Frame.size
  exact mul_right_comm _ _ _

theorem Timed.layers {a : Family × Fin r → ℝ} (h : Timed F τ a s.response)
    (ha : Measurable a) (hb : ∀ (t : F.Tone) i, |a (t.val.val,i)| ≤ Real.exp (δ * F.size t))
    (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (hd : 0 ≤ δ) (hab : α.val+δ < β.val) :
    PeriodLayers s α β τ (fun x => lower F r hab ha hb (h.map (F.put o α.width x))) := by
  have hp := Flow.Slot.put_analytic o α (F.slice o α.width)
  have ht : Tendsto (F.put o α.width) (𝓝 (F.slice o α.width)) (𝓝 o) :=
    by simpa only [F.put_slice] using hp.continuousAt.tendsto
  refine ⟨hτ,(le_add_of_nonneg_right hd).trans_lt hab,
    ((lower F r hab ha hb).analyticAt _).comp (h.analytic.comp_of_eq hp (F.put_slice o α.width)),?_⟩
  filter_upwards [ht.eventually s.response.eval] with x hx t i
  rw [← hx α (t.val.val,i),response_level]
  refine ((h.sum (F.put o α.width x) α (t.val.val,i)).mul_right _).congr_fun fun n => ?_
  change load F.ratio.val F.cost β.val t.val.val * (τ^n.natAbs *
    ((a (t.val.val,i) * F.damp α.val β.val t) * h.map (F.put o α.width x) (α,n,t.val.val,i))) =
    τ^n.natAbs * a (t.val.val,i) * _ * _
  rw [← load_damp F α.val β.val]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
