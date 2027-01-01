module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Slots

/-! Keep only the choices through the common early cutoff. The terminal function receives their full ordered list, including empty layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}

abbrev History := List (Finset (Finset Site))

def volume : History → ℕ
  | [] => 0
  | V :: L => size V + volume L

def labels (H : ℝ) (U : ℕ → Finset Site) (j : ℕ) := pieces (lattice H) (U j)

def branches (m : ℕ) (H : ℝ) (S D : Finset (Finset Site)) (M : Finset Site) :=
  (attached m H S M).filter (· ∈ packets H D)

theorem active_eq (m : ℕ) (H : ℝ) (S D : Finset (Finset Site)) (M : Finset Site) (k : ℕ) :
    active m H S D M k = (branches m H S D M).filter (fun V => size V ≤ k) := by
  ext
  simp only [active,branches,mem_filter,and_assoc]

def remainder (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (j : ℕ)
    (M : Finset Site) (V : Finset (Finset Site)) :=
  outside H (U (j+1)) (M ∪ output m V)

def accepted (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (j : ℕ) (M : Finset Site)
    (D : Finset (Finset Site)) : History → Prop
  | [] => True
  | V :: L => V ∈ branches m H (labels H U j) D M ∧
    accepted m H U (j+1) (nextMark m M V) (remainder m H U j M V) L

abbrev Leaf := History → ℂ → ℂ

def push (f : Leaf) (V : Finset (Finset Site)) : Leaf := fun L => f (V :: L)

def series (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (j : ℕ) (M : Finset Site)
    (D : Finset (Finset Site)) (f : Leaf) : ℕ → ℂ → ℂ
  | 0 => f []
  | n+1 => ∑ V ∈ branches m H (labels H U j) D M, (fun t : ℂ => t ^ size V) *
    series m H U (j+1) (nextMark m M V) (remainder m H U j M V) (push f V) n

theorem series_scale (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (j : ℕ) (M : Finset Site)
    (D : Finset (Finset Site)) (f : Leaf) (n : ℕ) (t a : ℂ) :
    series m H U j M D (fun L t => a * f L t) n t = a * series m H U j M D f n t := by
  induction n generalizing j M D f with
  | zero => rfl
  | succ n ih =>
    rw [series,series,Finset.sum_apply,Finset.sum_apply,mul_sum]
    refine sum_congr rfl fun V _ => ?_
    simp only [Pi.mul_apply]
    rw [show push (fun L t => a * f L t) V = fun L t => a * push f V L t from rfl,ih,
      mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
