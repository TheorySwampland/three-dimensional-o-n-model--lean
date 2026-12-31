module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Terminal

/-! Place each of the mixed, terminal and long-interval observations on
one planar chart. Only the last layer contributes a visible letter. -/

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

theorem located_first (h : L.Area 0 N) (hd : Disclosure (b ∘ Prod.snd) s)
    (u : Fin s.length) (S : Finset Site) :
    Located h b s (graded u S) (front ((r.volume t p hν).frame J) (atIndex s u) S) := by
  have hv (x y : L.State B U) (z : Site) (hz : z ∈ box N) :
      selectedPrefix b s (graded u S) ⟨(0,z),h.root hz⟩ x y ↔
        Passage.Cover.selected (atIndex s u) S z
          (firstCell ((r.volume t p hν).frame J) z x)
          (firstCell ((r.volume t p hν).frame J) z y) := by
    rw [r.initial_record t p hν h x z hz,r.initial_record t p hν h y z hz]
    exact graded_iff hd _ _ _ _ _
  exact ⟨fun _ _ _ he => congrArg (Prod.map History.single id) (r.initial_full t p hν he),
    fun x y z hz => (hv x y z hz).mpr,fun x y z hz => (hv x y z hz).mp⟩

theorem located_fine (h : L.Area (i+1) N) (hd : Disclosure (b ∘ Prod.snd) s)
    (u : Fin s.length) (S : Finset Site) :
    Located h b s (graded u S) (Passage.Cover.ports (r.fine t p hν i) (atIndex s u) S) := by
  have hv (x y : L.State B U) (z : Site) (hz : z ∈ box N) :
      selectedPrefix b s (graded u S) ⟨(i+1,z),h.root hz⟩ x y ↔
        Passage.Cover.selected (atIndex s u) S z
          ((r.fine t p hν i).cell z x) ((r.fine t p hν i).cell z y) := by
    rw [r.fine_record t p hν h x z hz,r.fine_record t p hν h y z hz]
    exact graded_iff hd _ _ _ _ _
  exact ⟨fun _ _ _ he => r.fine_full t p hν he,
    fun x y z hz => (hv x y z hz).mpr,fun x y z hz => (hv x y z hz).mp⟩

theorem located_start (h : L.Area 0 N) (s : List (Stage (Word B m × U))) :
    Located h b s (plain _) (((r.volume t p hν).frame J).terminal b) :=
  Located.terminal (fun _ _ _ he => r.initial_full t p hν he) (fun _ _ _ => Iff.rfl) rfl

theorem located_last (h : L.Area (i+1) N) (s : List (Stage (Word B m × U))) :
    Located h b s (plain _) ((r.fine t p hν i).terminal b) :=
  Located.terminal (fun _ _ _ he => r.fine_full t p hν he) (fun _ _ _ => Iff.rfl) rfl

theorem located_interval (h : L.Area (i+k+1) N) (s : List (Stage (Word B m × U))) :
    Located h b s (plain _) (Growth.terminal (r.volume t p hν).experiment i k) :=
  Located.terminal (fun _ _ _ he =>
    ⟨fun d => congrArg b (Layout.Area.sub he d),congrArg b (h.atom he)⟩)
    (fun _ _ _ => Iff.rfl) rfl

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
