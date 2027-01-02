module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Section

/-! Lift a normal kernel through a Borel parameter. The operator norm remains bounded by the old one and every row remains normal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open scoped Classical Topology NNReal

variable {A P Q : Type} [MeasurableSpace A] [MeasurableSpace P] [MeasurableSpace Q]
    {D : Map P Q} {d : P → A}

def lifted (hd : Measurable d) (h : Normal D) : Map P (A × Q) :=
  LinearMap.mkContinuous
    { toFun := sectionTable hd h
      map_add' := fun f g => Table.ext fun p =>
        map_add ((atRow p D).comp (N.slice (d p))) f g
      map_smul' := fun c f => Table.ext fun p =>
        map_smul ((atRow p D).comp (N.slice (d p))) c f }
    ‖D‖ (sectionTable_bound hd h)

theorem lifted_bound (hd : Measurable d) (h : Normal D) :
    ‖lifted hd h‖ ≤ ‖D‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (sectionTable_bound hd h)

theorem lifted_at (hd : Measurable d) (h : Normal D) (f : Table.Map (A × Q)) (p : P) :
    lifted hd h f p = D (N.slice (d p) f) p := rfl

theorem lifted_normal (hd : Measurable d) (h : Normal D) : Normal (lifted hd h) := by
  intro p f C hC hf ht
  apply h p (fun n => N.slice (d p) (f n)) C hC (fun n => (N.slice_bound _ _).trans (hf n))
  intro z
  simp only [N.slice_apply]
  exact ht (d p,z)

abbrev Rows (P Q : Type) [MeasurableSpace P] [MeasurableSpace Q] :=
  ↥(allowed (fun (_ : P) (_ : Q) => True))

instance : NormedAddCommGroup (Rows P Q) := (allowed _).normedAddCommGroup

instance : SeminormedAddCommGroup (Rows P Q) :=
  (allowed _).normedAddCommGroup.toSeminormedAddCommGroup

instance : NormedSpace ℝ (Rows P Q) := (allowed _).normedSpace

def bundle (h : Normal D) : Rows P Q :=
  ⟨D,h,fun p g hg => by
    rw [show g = 0 from Table.ext fun z => hg z trivial,map_zero]
    rfl⟩

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 1024

def sectionMap (hd : Measurable d) : Rows P Q →L[ℝ] Map P (A × Q) :=
  LinearMap.mkContinuous
    { toFun := fun B => lifted hd B.property.1
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => Table.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => Table.ext fun _ => rfl }
    1 (fun B => (lifted_bound hd B.property.1).trans_eq (one_mul _).symm)

theorem sectionMap_norm (hd : Measurable d) : ‖sectionMap (Q := Q) hd‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B =>
    (lifted_bound hd B.property.1).trans_eq (one_mul _).symm

theorem sectionMap_at (hd : Measurable d) (B : Rows P Q) (f : Table.Map (A × Q)) (p : P) :
    sectionMap hd B f p = B.val (N.slice (d p) f) p := rfl

theorem sectionMap_normal (hd : Measurable d) (B : Rows P Q) :
    Normal (sectionMap hd B) := lifted_normal hd B.property.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
