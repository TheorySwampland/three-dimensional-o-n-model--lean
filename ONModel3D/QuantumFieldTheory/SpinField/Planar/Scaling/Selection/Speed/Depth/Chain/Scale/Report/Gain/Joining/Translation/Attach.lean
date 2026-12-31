module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Contact

/-! Complex attachment layers with the actual parent register updated by each marked support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

variable {I X : Type} {S : Finset I} {R : Register X}

def total (S : Finset I) (w : I → ℂ) (f : Finset I → ℂ) :=
  ∑ V ∈ S.powerset, (∏ i ∈ V, w i) * f V

def rest (G : Mesh X) (S : Finset I) (U : I → Finset X) (P : Finset X)
    (w : I → ℂ) (f : Finset I → ℂ) (V : Finset I) :=
  total (free (G.neighbors S U) (G.hits S U P) S V) w (fun W => f (V ∪ W))

theorem collect (G : Mesh X) (S : Finset I) (U : I → Finset X) (P : Finset X)
    (w : I → ℂ) (f : Finset I → ℂ) :
    total S w f =
      ∑ V ∈ S.powerset with Attached (G.neighbors S U) (G.hits S U P) V,
        (∏ i ∈ V, w i) * rest G S U P w f V := by
  rw [total,Joining.Precision.Partition.regroup (G.neighbors S U) (G.hits S U P)]
  refine sum_congr rfl fun V _ => ?_
  rw [rest,total,mul_sum]
  exact sum_congr rfl fun W hw => by
    rw [prod_union (free_disjoint (mem_powerset.mp hw)),mul_assoc]

def keep (S : Finset I) (m j : ℕ) := if j ≤ m/4 then S else ∅

def retained (G : Mesh X) (S : Finset I) (U : I → Finset X) (P : Finset X)
    (w : I → ℂ) (g : Finset I → ℂ) (m j : ℕ) :=
  ∑ V ∈ S.powerset with Attached (G.neighbors S U) (G.hits S U P) V,
    (∏ i ∈ V, w i) * saved (keep S m j) V (g V)

/-- The late threshold always refers to the smaller of the two trials. -/
inductive Layers {X : Type} (m n L : ℕ) (B c u : ℝ) :
    ℕ → Register X → ℂ → ℂ → Prop
  | done {R : Register X} {x z : ℂ} (hx : ‖x‖ ≤ B) (hz : exp (c*m)*‖x-z‖ ≤ B) :
      Layers m n L B c u n R x z
  | step {j : ℕ} {R : Register X} {G : Mesh X} {I : Type}
      {S : Finset I} {U Y : I → Finset X} {w : I → ℂ} {d : I → ℕ}
      {f g : Finset I → ℂ}
      (hj : j < n) (hc : G.Capacity L)
      (hu : ∀ i ∈ S, (U i).card ≤ d i)
      (hy : ∀ i ∈ S, (Y i).card ≤ d i)
      (hb : ∀ a, ∑ i ∈ S with a ∈ U i, ‖w i‖ * exp (2*(d i:ℝ)) ≤ u*(1/4)^j)
      (more : ∀ V ⊆ S, Attached (G.neighbors S U) (G.hits S U (R.current j)) V →
        Layers m n L B c u (j+1) (Joining.Precision.Partition.next R j (V.biUnion Y))
          (rest G S U (R.current j) w f V) (g V)) :
      Layers m n L B c u j R (total S w f) (retained G S U (R.current j) w g m j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
