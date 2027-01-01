module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Return

/-! The contact corrections give a localized insertion on each finite support, with a common bound independent of that support. Their paired reverse sum is read on the original arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

variable {o : F.Tables} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
  {d : ℕ} (M : Motor F T d o)

open Filter
open scoped Topology

variable {G : Frame κ} {c : ℝ} {θ : Wide} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c θ o g x y) (v : ℝ → Fin d → ℝ)

open Precision.Seed (Bare)

namespace Plan

variable {t : ℝ} {f : Key G d → ℝ → Table.Map (Index d)}

def bare (a : Plan G f K t) (p : Setup G T u) (hc : 1 ≤ c)
    (hw : η.val < θ.val) (r : ℝ) (X : Finset Site) :
    Bare G u r X η θ (rate G T K d) :=
  Bare.ofRows hw (rate_one G T a.one d) (a.rows p hc r X)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem located (a : Plan G f K t) (p : Setup G T u) (hc : 1 ≤ c)
    (hw : η.val < θ.val) (r : ℝ) (X : Finset Site) :
    (a.bare p hc hw r X).Located :=
  Bare.located_ofRows hw (rate_one G T a.one d) (a.rows p hc r X)

def rooted (a : Plan G f K t) (p : Setup G T u) (hc : 1 ≤ c)
    (hw : η.val < θ.val) (r H : ℝ) :
    Bare.Rooted G u r H η θ (rate G T K d) :=
  Bare.Rooted.ofRows hw (rate_one G T a.one d) (fun X _ _ => a.rows p hc r X)

theorem base (a : Plan G (drive M e v) K t) (p : Setup G T u) (hc : 1 ≤ c)
    (hw : η.val < θ.val)
    (l : Wide) (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X))
    (hP : ∀ z, Slot.price G l.val z.2.val * P z = raw G g θ y 0 z.2.val) :
    HasSum (fun j => (-t)^j * (Slot.price G l.val w.val *
      N.eval _ ((a.bare p hc hw r X).run l j w) P))
      (∑ i : Key G d, c^(count w.val.2) *
        response M (raw F o θ x 0) (v 0) (move e.ends i.1) i.2 w.val) := by
  let L := Slot.price G l.val w.val •
    ((ContinuousLinearMap.apply ℝ ℝ P).comp (N.eval (Site × Fiber G u r X)))
  have hs := (a.reverse p hc l w).mapL L
  have he : L (∑ i : Key G d, ((p.correction i.1 i.2 l
      (drive M e v i 0) le_rfl X r).discount hc).run w) =
      ∑ i : Key G d, c^(count w.val.2) *
        response M (raw F o θ x 0) (v 0) (move e.ends i.1) i.2 w.val := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      correction_read M e v p hc i l w 0 ((drive_form M e v).self_of_nhds i) P hP
  rw [← he]
  exact hs.congr_fun fun j => by rw [map_smul]; rfl

end Plan

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
