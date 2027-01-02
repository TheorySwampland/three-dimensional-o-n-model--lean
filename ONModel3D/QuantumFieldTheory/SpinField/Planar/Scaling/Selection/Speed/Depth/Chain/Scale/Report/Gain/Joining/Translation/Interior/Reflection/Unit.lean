module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Tiny

/-! A single lattice unit works for every reflected leg and for the moving insertion in a fixed neighborhood of zero. The choice is independent of the jet order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection

open Network Network.Flow
open Network.Flow.Room (Proper)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Selection.Letter.Period.Magnetic.Short (Cloud locations units)
open Selection.Letter.Period.Magnetic.Short.Free.Fields (pairAt)
open Selection.Letter.Period.Magnetic.Insertion (depth colorAt)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {d s a : Spacing} {w : Flow.Family} {x y : Point 2}

set_option maxHeartbeats 950000

open Filter Exterior
open scoped Topology

structure Units (F : Frame κ) (w : Flow.Family) (x : Point 2) (s : Spacing) : Prop where
  pole : Distant F w x
  power : ∃ k : ℤ, s.val = F.period^k
  small : 32*F.protect*s.val < 1
  proper : Proper F (imageWord w x s)
  clear : ∀ i : Fin w.1, 32*F.protect*s.val <
    QFTInfra.Foundation.radius (reflected (locations w) x i - 0)

theorem choose_unit (hf : 0 < F.protect) (hw : Function.Injective (locations w))
    (hx : Distant F w x) : ∃ s, Units F w x s := by
  obtain ⟨hz,ht⟩ := Fin.cons_injective_iff.mp (shifted_free hw (hx.excludes hf))
  have hh : Tendsto (fun k => 32*F.protect*(F.finer k).val) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Joint.Detect.fine F).const_mul (32*F.protect)
  have h₁ : ∀ᶠ k in atTop, ∀ i : Fin w.1, 32*F.protect*(F.finer k).val <
      QFTInfra.Foundation.radius (reflected (locations w) x i - 0) := by
    refine eventually_all.mpr fun i => hh.eventually_lt_const ?_
    exact UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr (fun h => hz ⟨i,h⟩))
  have h₂ := Joint.Detect.tiny_legal F (w := imageWord w x Network.Flow.Frame.unit.2) ht
  obtain ⟨k,hk,h₃,h₄⟩ := ((hh.eventually_lt_const one_pos).and (h₁.and h₂)).exists
  have he := Joint.Detect.lattice F k
  exact ⟨F.finer k,hx,⟨_,he⟩,hk,⟨h₄,fun _ => Slot.tuned_of_power F he⟩,h₃⟩

theorem Units.one (h : Units F w x s) (hf : 1 ≤ F.protect) : s.val ≤ 1 := by
  have hs := mul_le_mul_of_nonneg_right hf s.property.le
  linarith only [h.small,hs,show 0 < s.val from s.property]

theorem Units.base (h : Units F w x s) :
    Proper F (Network.Flow.Frame.couple s s) := by
  obtain ⟨l,hl⟩ := h.power
  have ha := Slot.tuned_of_power F hl
  refine ⟨Network.Flow.Frame.couple_legal ?_,?_⟩
  · linarith only [h.small]
  intro i
  change Fin 2 at i
  fin_cases i <;> exact ha

def separation (h : Units F w x s) (hf : 0 < F.protect) (i : Fin w.1) : Spacing :=
  ⟨QFTInfra.Foundation.radius (locations w i - x),zero_lt_one.trans (h.pole.positive hf i)⟩

theorem Units.pair (h : Units F w x s) (hf : 1 ≤ F.protect)
    (hw : Proper F w) (i : Fin w.1) :
    Proper F (pairAt (separation h (zero_lt_one.trans_le hf) i) (depth w i) s) := by
  refine pair_proper (hw.tuned i) h.power ?_
  change F.protect*(w.2 i).first + F.protect*s.val <
    QFTInfra.Foundation.radius (locations w i - x)
  exact (add_le_add_right (mul_le_of_le_one_right (zero_le_one.trans hf) (h.one hf)) _).trans_lt
    ((lt_add_one _).trans (h.pole i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
