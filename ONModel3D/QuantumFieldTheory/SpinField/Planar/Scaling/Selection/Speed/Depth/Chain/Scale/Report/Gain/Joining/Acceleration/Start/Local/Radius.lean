module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop

/-! Cap the placement radius at a fixed local scale. The empty graph has exactly the cap as its placement radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

def centers (w : Flow.Family) (i : Fin w.1) := (w.2 i).center

def radii (w : Flow.Family) (i : Fin w.1) := (w.2 i).first

theorem radii_pos (w : Flow.Family) (i : Fin w.1) : 0 < radii w i := (w.2 i).first_pos

def cap (b : ℝ) (w : Flow.Family) (y : Space) : ℝ :=
  if w.1 = 0 then b else min b (reach (centers w) (radii w) y)

theorem cap_le (b : ℝ) (w : Flow.Family) (y : Space) : cap b w y ≤ b := by
  unfold cap
  split
  · exact le_rfl
  exact min_le_left _ _

theorem cap_pos (hb : 0 < b) (w : Flow.Family) (y : Space) : 0 < cap b w y := by
  unfold cap
  split
  · exact hb
  · rename_i hw
    have : Nonempty (Fin w.1) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hw)
    exact lt_min hb (reach_pos (radii_pos w) _)

theorem cap_measurable (b : ℝ) : Measurable (fun p : Flow.Family × Space => cap b p.1 p.2) := by
  have he : Measurable fun y : Space => WithLp.ofLp y :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable
  have hm : Measurable fun p : Flow.Family × Space => reach (centers p.1) (radii p.1) p.2 := by
    have h := measurable_clearance.comp (measurable_fst.prodMk (he.comp measurable_snd))
    simpa only [Function.comp_def,clearance_eq,Volume.center,WithLp.toLp_ofLp] using! h
  exact Measurable.ite ((measurable_length.comp measurable_fst) (measurableSet_singleton 0))
    measurable_const (measurable_const.min hm)

theorem cap_witness {y : Space} (hb : cap b w y < b) :
    ∃ i, max (dist y (center (centers w i))) (radii w i) = cap b w y := by
  unfold cap at *
  split at hb
  · exact (lt_irrefl _ hb).elim
  rename_i hw
  have : Nonempty (Fin w.1) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hw)
  rw [ite_eq_right hw,min_eq_right ((min_lt_iff.mp hb).resolve_left (lt_irrefl _)).le]
  obtain ⟨i,hi⟩ := reach_attained (z := centers w) (s := radii w) y
  exact ⟨i,hi.symm⟩

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
