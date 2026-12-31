module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Masks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Cells

/-! The initial and later cell descriptions reveal exactly the required
masked parent. Outside the chart only coordinate dependence is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter
open Joining.Shield.Frontier.Letter.Physical (daughter Closed)
open Joining.Shield.Layer (Target Mask Below)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile index_mem)
open Recovery.Layer.Band.Tree (child child_mem extent combine grid child_child offset index_iff)
open scoped Classical

variable {m i k n N : ℕ} {L R : Layout m} {z : Site}

open History (Stage grade)
open Joining.Shield.Layer.Sensor (parent)
open Joining.Shield.Layer (selectedPrefix)
open Joining.Shield.Frontier.Letter.Physical (feed_zero feed_succ extract)
open Recovery.Letter (Word)
variable {B U : Type} {b : U → B} {s : List (Stage (Word B m × U))}
    {h : L.Area n N} {Q : Ports (L.State B U)} {a : Mask s.length}

open StatisticalMechanics NonGaussian MeasureTheory Carrier
open History (atIndex Disclosure)
open Growth.Private (frame Frame)
open UniqueCFT.Report (Law)
variable [Fintype B] [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    (r : Rows L B) (t : Balance.Track B ρ J b G) (p : Prices L B)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

namespace Rows

def fine (i : ℕ) := frame t i (r.volume t p hν).experiment (r.record t p hν)

theorem first_record (x : L.State B U) (z : Site) :
    firstCell ((r.volume t p hν).frame J) z x = (L.input x z,L.atom 0 x z) := by
  change (L.input x (child 0 z (History.origin 0)),L.atom 0 x z) = _
  simp [child,Stress.Fixed.Construction.Mesh.Root.Block.width,History.origin]

theorem fine_record (h : L.Area (i+1) N) (x : L.State B U) (z : Site)
    (hz : z ∈ box N) :
    (r.fine t p hν i).cell z x = parent b ⟨(i+1,z),h.root hz⟩ x := by
  refine Prod.ext ?_ (L.atom_eq x (h.root hz))
  refine Eq.trans ?_ (feed_succ x (h.root hz)).symm
  exact funext fun d => congrArg (b ∘ L.atom i x) ((h.1 z hz).2 d).symm

theorem initial_full {h : L.Area 0 N} {x y : L.State B U} {z : Site}
    (he : h.Equal z x y) :
    ((r.volume t p hν).frame J).cell z x = ((r.volume t p hν).frame J).cell z y := by
  have hh := r.first_record t p hν x z
  have hu := r.first_record t p hν y z
  have he' := hh.trans ((Prod.ext (Layout.Area.input he) (h.atom he)).trans hu.symm)
  exact Prod.ext (History.single_injective (congrArg Prod.fst he'))
    (show (firstCell ((r.volume t p hν).frame J) z x).2 =
      (firstCell ((r.volume t p hν).frame J) z y).2 from congrArg Prod.snd he')

theorem fine_full {h : L.Area (i+1) N} {x y : L.State B U} {z : Site}
    (he : h.Equal z x y) :
    (r.fine t p hν i).cell z x = (r.fine t p hν i).cell z y :=
  Prod.ext (funext fun d => congrArg b (Layout.Area.sub (k := 0) he d)) (h.atom he)

theorem initial_record (h : L.Area 0 N) (x : L.State B U) (z : Site)
    (hz : z ∈ box N) :
    firstCell ((r.volume t p hν).frame J) z x = parent b ⟨(0,z),h.root hz⟩ x := by
  rw [r.first_record]
  exact Prod.ext (feed_zero (b := b) x (h.root hz)).symm (L.atom_eq x (h.root hz))

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
