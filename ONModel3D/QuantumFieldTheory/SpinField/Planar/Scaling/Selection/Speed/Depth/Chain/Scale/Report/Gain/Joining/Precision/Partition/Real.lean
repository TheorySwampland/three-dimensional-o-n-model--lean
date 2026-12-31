module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Transition

/-! Split a real normalized partition into the component meeting
the registered parents and all admissible exterior clusters. The
denominator is the same real number on every branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition

open Finset Reference
open Acceleration.Register (Geometry title output lattice)
open Translation.Packet (Choice choices assemble attached packets Includes advance)
open Translation.Vacuum (available distant)
open Shield.Frontier.Letter (Mesh Register)
open scoped Classical

variable {m n L j : ℕ} {H r u δ B a K z : ℝ}
    {S P D V T : Finset (Finset Site)} {M : Finset Site}
    {R : Register Site} {v : ℕ → ℝ}

variable {Q E F : Region → Type} [∀ X, Fintype (Q X)]
    [∀ X, NormedAddCommGroup (E X)] [∀ X, NormedSpace ℝ (E X)]
    [∀ X, NormedAddCommGroup (F X)] [∀ X, NormedSpace ℝ (F X)]

open Translation.Packet (marked packets_eq)

def value (H : ℝ) (D : Objects) (z : ℝ) (f : Objects → ℝ) :=
  (∑ W ∈ packets H D, f W) / z

def outside (m : ℕ) (H : ℝ) (P : Objects) (M : Region) (V : Objects) :=
  distant (lattice H) P (M ∪ output m V)

def Factors (m : ℕ) (H : ℝ) (S D P : Objects) (M : Region)
    (f : Objects → ℝ) (d : ∀ X, Q X → E X) (p : Assembly F m H S)
    (b : ∀ V T, Grouped Q E F V T) :=
  ∀ V ∈ attached m H S M, V ∈ packets H D →
    ∀ T ∈ packets H (outside m H P M V), ∀ c : Choice m H S T,
      f (V ∪ assemble c) = b V T (fun X => d X.val) (fun Y => p Y.val (c Y))

variable {f : Objects → ℝ} {d : ∀ X, Q X → E X} {p : Assembly F m H S}
    {b : ∀ V T, Grouped Q E F V T}

theorem Factors.split (h : Factors m H S D P M f d p b)
    (g : Geometry m H r u δ) (hs : ∀ X ∈ S, Count.Connected H X)
    (hp : ∀ X ∈ P, Count.Connected H X) (hi : Includes m H S P)
    (hd : D ⊆ S) (he : available (lattice H) (title m) S M ⊆ D) :
    value H D z f =
      ∑ V ∈ attached m H S M, (∏ X ∈ V, payment d X) *
        if V ∈ packets H D then value H (outside m H P M V) z (fun T => reading (b V T) d p)
        else 0 := by
  rw [value,Translation.Packet.marked g hs hi hd he,sum_div]
  refine sum_congr rfl fun V hv => ?_
  by_cases hx : V ∈ packets H D
  · have hc : ∀ X ∈ outside m H P M V, Count.Connected H X :=
      fun X hX => hp _ (mem_filter.mp hX).1
    rw [ite_eq_left hx,ite_eq_left hx,value,← mul_div_assoc,mul_sum]
    refine congrArg (· / z) ?_
    rw [packets_eq hc]
    refine sum_congr rfl fun T hT => ?_
    have hh : T ∈ packets H (outside m H P M V) := by rw [packets_eq hc]; exact hT
    exact (sum_congr rfl fun c _ => h V hv hx T hh c).trans (sum_reading _ _ _)
  simp only [ite_eq_right hx,zero_div,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition
end
