module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Exterior

/-! Translate all contact terms at once inside their common interval of convergence. -/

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

open Filter
open scoped Topology

variable {o : F.Tables} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {d : ℕ} (M : Motor F T d o)
    {G : Frame κ} {c t : ℝ} {θ : Wide} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c θ o g x y) (v : ℝ → Fin d → ℝ)

namespace Plan

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem translate {f : Key G d → ℝ → Table.Map (Index d)}
    (A : Plan G f K t) (p : Setup G T u) (hc : 1 ≤ c)
    (l : Wide) (w : Fiber G u r X) (z : ℝ) (hz : ∀ i, ‖z‖ < (A.radius i : ℝ)) :
    HasSum (fun n : ℕ => z^n • (A.rows p hc r X l n).run w)
      (∑ i : Key G d, ((p.correction i.1 i.2 l (f i (t+z)) le_rfl X r).discount hc).run w) := by
  have h := hasSum_sum (s := Finset.univ) fun i _ =>
    p.translate i.1 i.2 A.one hc (A.series i) (hz i) l w
  exact h.congr_fun fun n => by rw [rows_run,Finset.smul_sum]

theorem read (A : Plan G (drive M e v) K t) (p : Setup G T u) (hc : 1 ≤ c)
    {l₀ l₁ : Wide} (hw : l₀.val < l₁.val) (z : ℝ)
    (hz : ∀ i, ‖z‖ < (A.radius i : ℝ))
    (h : ∀ (i : Key G d) n j, drive M e v i (t+z) (n,j,i.2) =
      v (t+z) i.2 * (coefficient M (move e.ends i.1)).form (raw F o θ x (t+z)) (n,j,i.2))
    (l : Wide) (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X))
    (V : Site → Flow.Family → ℝ)
    (hP : ∀ z, Slot.price G l.val z.2.val * P z = Start.Transfer.amount c z.2.val * V z.1 z.2.val) :
    HasSum (fun j => z^j * (Slot.price G l.val w.val *
      N.eval _ ((A.bare p hc hw r X).run l j w) P))
      (Start.Transfer.amount c w.val * ∑ i : Key G d,
        exterior M (raw F o θ x (t+z)) V (v (t+z)) (move e.ends i.1) i.2
          (fun m => cell G u r X (leg w.val m)) w.val) := by
  let L := Slot.price G l.val w.val •
    ((ContinuousLinearMap.apply ℝ ℝ P).comp (N.eval (Site × Fiber G u r X)))
  have hs := (A.translate p hc l w z hz).mapL L
  have hl := hs.congr_fun (g := fun j => z^j * (Slot.price G l.val w.val *
    N.eval _ ((A.bare p hc hw r X).run l j w) P)) fun j => by rw [map_smul]; rfl
  convert hl using 1
  rw [map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (exterior_read M e v p hc i l w (t+z) (h i) P V hP).symm

end Plan

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
