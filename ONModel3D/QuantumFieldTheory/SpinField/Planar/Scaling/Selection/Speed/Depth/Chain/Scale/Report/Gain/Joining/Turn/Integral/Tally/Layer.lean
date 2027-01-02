module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Leaf

/-! Price each density integral before summing over the number of marked spheres at the two ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally

open Network Network.Flow MeasureTheory
open Network.Flow.Frame (unit)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {W : Flow.Family → ℝ}
    {o : F.Tables} {P : Type} [MeasurableSpace P]
    {i j : Fin F.ends.count} {c b : Fin 2}

open Joint.Density (unitExterior staged funded Priced)
variable {d : ℕ} (E : F.Quantity o (Frame.Place d)) (hE : E.weight = F.placed d)

def inside (T : Tuning κ) :=
  staged E hE (F.husk T) (F.measurable_husk T) (F.shells T) (F.measurableSet_shells T)
    (F.diagram.pull (F.husk T) (F.measurable_husk T)) T.fine

def outside (T : Tuning κ) (i : Fin F.ends.count) :=
  staged E hE (F.core' i) (F.measurable_core' i) (F.beyond T id 1)
    (F.measurableSet_beyond T measurable_id 1)
    (F.diagram.pull (fun p => pad (F.core' i p) p.1)
      (measurable_pad.comp ((F.measurable_core' i).prodMk measurable_fst))) T.fine

variable (ha : Room.Ample F T F.bound) (hf : Fit F)
include ha

theorem inside_paid (p : Rooted) (l : Fin d) :
    Paid (inside E hE T) (F.rest d) (p,l) := by
  have h : Priced F (F.diagram.pull (F.husk T) (F.measurable_husk T)) (F.rest d) p :=
    fun _ n => ha.husk_price p.1 p.2.1 p.2.2 n
  exact fun n => Weight.trim_eq (funded E hE (F.husk T) (F.measurable_husk T)
    (F.shells T) (F.measurableSet_shells T) _ _ p T.fine h l n)

include hf in
theorem outside_paid (i : Fin F.ends.count) (l : Fin d) :
    Paid (outside E hE T i) (Weight.one.pull Prod.fst measurable_fst) (unit,l) := by
  have h : Priced F (F.diagram.pull (fun p => pad (F.core' i p) p.1)
      (measurable_pad.comp ((F.measurable_core' i).prodMk measurable_fst)))
      (Weight.one.pull (Prod.fst : Flow.Sphere × Fin d → Flow.Sphere) measurable_fst) unit :=
    fun _ n => ha.core_price hf i unit n
  exact fun n => Weight.trim_eq (funded E hE (F.core' i) (F.measurable_core' i)
    (F.beyond T id 1) (F.measurableSet_beyond T measurable_id 1) _ _ unit T.fine h l n)

theorem halo (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) (p q : Rooted)
    (l : Fin d) (r : ℝ)
    (he : ∀ n, (inside E hE T).form W ((p,l),n) = r * (inside E hE T).form W ((q,l),n)) :
    (F.halo T E hE G hG).form W (p,l) = r * (F.halo T E hE G hG).form W (q,l) :=
  count G hG (inside_paid E hE ha p l) (inside_paid E hE ha q l) r he

include hf in
theorem tail (i j : Fin F.ends.count) (l : Fin d) (r : ℝ)
    (he : ∀ n, (outside E hE T i).form W ((unit,l),n) =
      r * (outside E hE T j).form W ((unit,l),n)) :
    (F.tail T E hE).form W (i,l) = r * (F.tail T E hE).form W (j,l) := by
  rw [tail_form E hE ha,tail_form E hE ha]
  exact count (F.flat o) rfl (outside_paid E hE ha hf i l) (outside_paid E hE ha hf j l) r he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally
end
