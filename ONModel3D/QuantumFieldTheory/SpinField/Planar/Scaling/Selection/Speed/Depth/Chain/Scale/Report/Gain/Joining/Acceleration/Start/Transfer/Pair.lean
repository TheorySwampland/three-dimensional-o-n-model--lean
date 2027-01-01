module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Joint

/-! The sum law for a physical test is linear in the insertion, including when the observation depends on the newly registered cell. -/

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

open Precision.Seed (Bare)

variable {a₀ θ : Wide} {C D K' z : ℝ}

def RootPair (I : Bare F u r X a₀ θ K) (z : ℝ) (a : Wide) (c : ℝ)
    (w : Fiber F u r X) (P : Table.Map (Site × Fiber F u r X)) (L : ℝ) : Prop :=
  HasSum (fun j => z^j * (Slot.price F a.val w.val * N.eval _ (I.run a j w) P))
    (amount c w.val * L)

theorem RootPair.add {I : Bare F u r X a₀ θ K} {J : Bare F u r X a₀ θ C}
    {w : Fiber F u r X} {P : Table.Map (Site × Fiber F u r X)}
    (h : RootPair I z a c w P D) (h' : RootPair J z a c w P K') :
    RootPair (I.add J) z a c w P (D + K') := by
  rw [RootPair,mul_add]
  refine (HasSum.add h h').congr_fun fun j => ?_
  simp only [Bare.add,map_add,_root_.add_apply,mul_add]

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
