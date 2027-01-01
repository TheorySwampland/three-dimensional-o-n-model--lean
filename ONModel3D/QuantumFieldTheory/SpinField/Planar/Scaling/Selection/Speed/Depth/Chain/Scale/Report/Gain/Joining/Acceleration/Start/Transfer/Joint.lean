module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Addition

/-! Combine the contact, unit, shell and volume rows. Each root kernel uses the same four expansions for all connected supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace RealArc

variable {G : Frame κ} {o : F.Tables} {g : G.Tables} {a₀ : Wide}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Local.Repricing F G c a₀ o g x y}

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}

variable {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}

open Network.Volume (Space)
open Precision.Seed (Bare)
open scoped NNReal

variable {b t : ℝ} {θ : Wide} {E : Set (Flow.Family × Space)}

namespace Stage

variable {M : Rates} (A : Stage e s hK hc v M t)
    (h : Ample G T K) (hs : Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val) (hE : MeasurableSet E)

def rate (G : Frame κ) (T : Tuning κ) (b r : ℝ) (d : ℕ) (M : Rates) :=
  Start.Contact.rate G T M.contact d + M.drift + M.shell + Bulk.rate G T b r M.bulk

def bare (X : Finset Site) : Bare G u r X a₀ θ (rate G T b r d M) :=
  (((A.contact.bare hs hc hw r X).add
      (Drift.bare G u r X A.drift hw A.drift_one)).add
    (Shell.bare A.shell (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.shell_small))
      (shell_law e s hK hc v h hs) hw A.shell_one X)).add
    (Bulk.bare hb hE A.bulk (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.bulk_small))
      (bulk_law e s hc v h hs hb) hw A.bulk_one X)

def rooted (H : ℝ) : Bare.Rooted G u r H a₀ θ (rate G T b r d M) :=
  (((A.contact.rooted hs hc hw r H).add
      (Drift.rooted G u r H A.drift hw A.drift_one)).add
    (Shell.rooted A.shell (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.shell_small))
      (shell_law e s hK hc v h hs) hw A.shell_one H)).add
    (Bulk.rooted hb hE A.bulk (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.bulk_small))
      (bulk_law e s hc v h hs hb) hw A.bulk_one H)

theorem centered {H : ℝ} (hX : Precision.Count.Connected H X) (h₀ : Register.anchor X = 0) :
    (A.rooted h hs hb hw hE H).kernel X hX h₀ = A.bare h hs hb hw hE X := rfl

end Stage
end RealArc

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
