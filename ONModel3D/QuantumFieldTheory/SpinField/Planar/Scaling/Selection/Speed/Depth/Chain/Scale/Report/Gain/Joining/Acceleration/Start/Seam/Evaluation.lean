module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Combination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Pair

/-! Sum the measured response of each marked sphere against the observation belonging to its registered cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

open Transfer.Shell (test)
open Precision.Seed (Bare)

variable {B : ℝ → Operator} {ρ : ℝ≥0} {t : ℝ} {θ : Wide}
    (e : Expansion B K ρ t) (hs : 0 < ρ) (h : ∀ x, Law F u r a₀ (B x))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K)

open Transfer (RootPair Values Reads)

def reading (L : Reading) (z : ℝ) (a : Wide) (w : Fiber F u r X) (V : Site → Values) :=
  ∑ m ∈ markSet w.val, L z (a,m,w.val) (V (mark m w))

def Accepts (F : Frame κ) (u r : ℝ) (a₀ : Wide) (c : ℝ)
    (D : Operator) (L : Root → Values → ℝ) : Prop :=
  ∀ {X : Finset Site} {p : Root}, Carrier F u r X p.2.2 →
    IsMark p.2.2 p.2.1 → a₀.val ≤ p.1.val →
    ∀ (f : Table.Map Flow.Family) (V : Values), Reads F u r X false p.1 f c V →
      Slot.price F p.1.val p.2.2 * D f p = Transfer.amount c p.2.2 * L p V

theorem pair {L : Reading} (z : ℝ) (hz : ‖z‖ < (ρ:ℝ))
    (he : Accepts F u r a₀ c (B (t+z)) (L (t+z))) (ha : a₀.val ≤ a.val)
    (w : Fiber F u r X) (P : Table.Map (Site × Fiber F u r X)) (V : Site → Values)
    (hP : ∀ y, Slot.price F a.val y.2.val * P y = Transfer.amount c y.2.val * V y.1 y.2.val) :
    RootPair (bare e hs h hw hK X) z a c w P (reading L (t+z) a w V) := by
  have ht := (translate e hs h hw hK z hz ha w P).mul_left (Slot.price F a.val w.val)
  have hu := ht.congr_fun (g := fun n => z^n * (Slot.price F a.val w.val *
    N.eval _ ((bare e hs h hw hK X).run a n w) P)) (fun _ => mul_left_comm ..)
  unfold RootPair
  convert hu using 1
  rw [reading,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  symm
  refine he (p := (a,m,w.val)) w.property (mem_markSet.mp hm) ha _ _ ?_
  intro v hv
  exact (congrArg (Slot.price F a.val v * ·) (Transfer.Shell.test_eq P (mark m w) hv)).trans
    (hP (mark m w,⟨v,hv⟩))

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
