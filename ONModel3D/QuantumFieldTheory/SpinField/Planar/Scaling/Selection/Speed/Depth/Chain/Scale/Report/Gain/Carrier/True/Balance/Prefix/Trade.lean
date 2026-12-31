module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Remote

/-! Move the scheduled coordinate to every site of the panel while holding the marked insertion fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Critical.Cut (box_subset)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Meet.Reading.Orbit.Insertion (Degree)
open scoped Classical

variable {X A B : Type} {s r a m n k N l d t i j : ℕ} {z : Site}
    {f g : Word X s → ℝ} {P : Precision} {R : Finset (Fin (d+1))}
open Meet.Taylor (table)
open MeasureTheory Reference
variable [Fintype X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Marginals X} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {y : X → A} {b c : Site → X → B} {u : Site}
    {E F G Z : Word X N → ℝ} {w : ℕ}
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
variable {U V : Word X a → ℝ} {hh : Homogeneous q}
    {v : Site} {W : Word X N → ℝ}

open StatisticalMechanics (mem_move)
variable {M C : Type} {α : X → M} {γ : X → C} {μ : Schedule}

theorem Tilt.scheduled_adjacent (he : Tilt P a w E f)
    (h : FrameAt P p y hq k d s l a w N) (hh : Homogeneous q)
    (hb : ActiveBand P (p N) α γ k d s) (μ : Schedule) (hv : v ∈ box l) :
    NormLE q k (P.err (24*(d+1)+6)) (
      predictor (p N) y hq (scheduled (p N) α γ μ (-v) d E (placed f N 0)) -
      translate hh (-v) (predictor (p N) y hq (scheduled (p N) α γ μ 0 d E (placed f N v)))) := by
  obtain ⟨_,h₁,h₂,_⟩ := h.layout.levels
  have ht (z : Site) (hz : z ∈ box l) := he.scheduled_align h hb μ hz
    (placed_bound (P.pow_pos 12).le (g := f)
      (fun x => (he.cell x).trans (P.pow_mono (by decide))) a v)
    (placed_reads hv (by omega) f)
  have hv' := move_inside hv (by omega : l+s ≤ a)
  have hs := ht 0 (Critical.mem_box_norm.mpr (by simp))
  have ht' := ht (-v) (neg_inside hv)
  rw [placed_crop _ hv',zero_add] at hs
  rw [placed_crop _ hv',neg_add_cancel] at ht'
  exact (h.send N).adjacent (h.send a) hh h.layout.order _ _ hs ht'

theorem Tilt.scheduled_trade [Nonempty X] (he : Tilt P a w E f)
    (h : FrameAt P p y hq k d s l a w N) (hh : Homogeneous q)
    (hb : ActiveBand P (p N) α γ k d s) (hx : (Fintype.card X:ℝ) ≤ P.H) (μ : Schedule) :
    Turn P hh hq k N (24*(d+1)+9)
      (predictor (p N) y hq (fun x => ∑ v ∈ box a, scheduled (p N) α γ μ 0 d E (placed f N v) x) -
       predictor (p N) y hq (fun x => ∑ v ∈ box N, scheduled (p N) α γ μ v d E (placed f N 0) x)) := by
  have hf (u : Site) := placed_bound (P.pow_pos 12).le (g := f)
    (fun x => (he.cell x).trans (P.pow_mono (by decide))) N u
  have hk := h.layout.order
  have h₁ := h.layout.levels.2.2.1
  have h₂ := h.layout.cover
  have h₀ : (0:Site) ∈ box N := Critical.mem_box_norm.mpr (by simp)
  refine (h.send N).exchange (l := l) hh hk (by omega) (by omega) (by omega)
    h.layout.room h.layout.size ?_ ?_ ?_ (fun v hv => he.scheduled_adjacent h hh hb μ hv)
  · intro v _ x
    have hu : ∀ x, |E x| ≤ P.H^12 :=
      fun x => (he.bound h.layout.room x).trans (P.pow_mono (by decide))
    refine (μ.change_bound (H := fun S =>
      Fibre.response (p N) (chart (branch α γ S)) d E (placed f N v) x)
      h₀ (fun _ => response_cap P _ _ d hu (hf v) x)).trans ?_
    exact (P.increase (by norm_num : (2:ℝ) ≤ 256) _).trans (P.pow_mono (by omega))
  · intro v _ hv
    exact ((he.scheduled_outer h hb hx μ (hf v)
      (h.layout.outside hv f)).post hk (terminal y)).relax (by omega)
  intro v hv hl
  exact (he.scheduled_remote h hb μ hv hl).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
