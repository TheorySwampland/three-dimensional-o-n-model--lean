module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Scope

/-! Pull a supported observation through one visit from either ambient box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open scoped Classical

variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}

open Activation.Record (Inside)

structure Relates (hv : X ⊆ V) (hw : X ⊆ W)
    (f : Table.Map (Site × Fiber F u r V)) (g : Table.Map (Site × Fiber F u r W)) : Prop where
  left : ∀ z ∈ V, z ∉ X → ∀ w, f (z,w) = 0
  right : ∀ z ∈ W, z ∉ X → ∀ w, g (z,w) = 0
  same : ∀ z ∈ X, ∀ w, f (z,enlarge hv w) = g (z,enlarge hw w)

theorem trim_nest (h : X ⊆ V) {w : State I Z F u r X} (hs : sites w ⊆ X) :
    trim X (nest h w) = w := by
  have he : w.2.1 ∩ X = w.2.1 := inter_eq_left.mpr hs
  simp only [trim,nest,enlarge,he,Acceleration.Start.Local.clip,dite_eq_left w.2.2.property]

theorem retain_nest (h : X ⊆ V) (w : State I Z F u r X) : retain X (nest h w) = 1 := by
  have he : tracked w ⊆ X ∧ Carrier F u r X (nest h w).2.2.val :=
    ⟨inter_subset_right,w.2.2.property⟩
  rw [retain,tracked_nest,ite_eq_left he]

theorem inside_test (f : Table.Map (State I Z F u r X)) :
    Inside tracked X (restrictTest W f) := by
  intro w hw
  rw [restrict_apply,retain,ite_eq_right (fun h => hw h.1),zero_mul]

def inspect (S : Finset Site) (l : Label I Z) (f : Table.Map (State I Z F u r V)) :=
  N.pre (Bare.track S) (Bare.measurable_track S)
    (N.pre (Prod.mk l) (measurable_const.prodMk measurable_id) f)

theorem inspect_zero {S : Finset Site} {l : Label I Z} {f : Table.Map (State I Z F u r V)}
    (hf : Inside tracked X f) (z : Site) (hz : z ∈ V) (hx : z ∉ X) (w : Fiber F u r V) :
    inspect S l f (z,w) = 0 := by
  rw [inspect,N.pre_apply,N.pre_apply]
  apply hf
  change ¬ (Bare.track S (z,w)).1 ∩ V ⊆ X
  simp only [Bare.track,ite_eq_left hz]
  exact fun h => hx (h (mem_inter.mpr ⟨mem_insert_self ..,hz⟩))

theorem inspect_nest (hv : X ⊆ V) {S : Finset Site} (hs : S ⊆ X) (l : Label I Z)
    (f : Table.Map (State I Z F u r V)) {z : Site} (hz : z ∈ X) (w : Fiber F u r X) :
    inspect S l f (z,enlarge hv w) = f (nest hv (l,insert z S,w)) := by
  rw [inspect,N.pre_apply,N.pre_apply]
  simp only [Bare.track,ite_eq_left (hv hz),nest,inter_eq_left.mpr (insert_subset hz hs)]

theorem inspect_related (hv : X ⊆ V) (hw : X ⊆ W)
    {S : Finset Site} (hs : S ⊆ X) (l : Label I Z)
    {f : Table.Map (State I Z F u r V)} (hf : Inside tracked X f) :
    Relates hv hw (inspect S l f)
      (inspect S l (restrictTest W (N.pre (nest hv) (measurable_nest hv) f))) := by
  refine ⟨inspect_zero hf,inspect_zero (inside_test _),?_⟩
  intro z hz w
  have h' : sites (l,insert z S,w) ⊆ X := insert_subset hz hs
  rw [inspect_nest hv hs l f hz,inspect_nest hw hs l _ hz,restrict_apply,retain_nest,
    one_mul,trim_nest hw h',N.pre_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
