module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Factors
import Mathlib.Tactic.Ring

/-! Remove one common scalar per layer, carrying the quotient in the next denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Acceleration.Register (Geometry lattice)
open Translation.Packet (packets packets_eq)
open Translation.Vacuum (blocks distant)
open Precision.Partition (Region Objects Grouped payment extract normalize value)
open scoped Classical

variable {m : ℕ} {H r u δ z : ℝ}
    {S P D V T : Objects} {M : Region}
    {Q E F : Region → Type} [∀ X, Fintype (Q X)]
    [∀ X, NormedAddCommGroup (E X)] [∀ X, NormedSpace ℝ (E X)]
    [∀ X, NormedAddCommGroup (F X)] [∀ X, NormedSpace ℝ (F X)]


def Scaled (A : ℝ) (m : ℕ) (H : ℝ) (S D P : Objects) (M : Region)
    (f : Objects → ℝ) (d : ∀ X, Q X → E X) (p : Assembly F m H S)
    (b : ∀ v : Marked, ∀ T, Grouped Q E F v.1 T) :=
  ∀ v ∈ attached m H S M, v.1 ∈ packets H D →
    (∑ T ∈ packets H (outside m H P M v), ∑ c : Choice m H S T, cost c * f (v.1 ∪ assemble c)) =
      A * (∏ X ∈ v.1, payment d X) *
        ∑ T ∈ packets H (outside m H P M v), reading (b v T) d p

variable {A : ℝ} {f : Objects → ℝ} {d : ∀ X, Q X → E X} {p : Assembly F m H S}
    {b : ∀ v : Marked, ∀ T, Grouped Q E F v.1 T}

theorem scaled (h : ∀ v ∈ attached m H S M, v.1 ∈ packets H D →
    ∀ T ∈ packets H (outside m H P M v), ∀ c : Choice m H S T,
      cost c * f (v.1 ∪ assemble c) = A * b v T (fun X => d X.val) (fun Y => p Y.val (c Y))) :
    Scaled A m H S D P M f d p b := by
  intro v hv hx
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  refine (sum_congr rfl (fun c _ => h v hv hx T hT c)).trans ?_
  rw [← mul_sum,sum_reading,mul_assoc]

theorem Factors.scaled {M' : ∀ V T, Grouped Q E F V T} (h : Factors m H S D P M f d p M') :
    Scaled 1 m H S D P M f d p (fun v => M' v.1) :=
  Draw.scaled fun v hv hx T ht c => (h v hv hx T ht c).trans (one_mul _).symm

theorem Scaled.split (h : Scaled A m H S D P M f d p b)
    (g : Geometry m H r u δ) (hp : ∀ X ∈ P, Precision.Count.Connected H X)
    (hi : Includes m H S P) (hd : D ⊆ S) (he : Available m H S D M) :
    Precision.Partition.value H D z f =
      ∑ v ∈ attached m H S M, price v.1 * ((∏ X ∈ v.1, payment d X) *
        if v.1 ∈ packets H D then Precision.Partition.value H (outside m H P M v)
          (z / A) (fun T => reading (b v T) d p) else 0) := by
  rw [Precision.Partition.value,marked g hi hd he,sum_div]
  refine sum_congr rfl fun v hv => ?_
  by_cases hx : v.1 ∈ packets H D
  · have hc : ∀ X ∈ outside m H P M v, Precision.Count.Connected H X :=
      fun X hX => hp _ (mem_filter.mp hX).1
    rw [ite_eq_left hx,ite_eq_left hx,Precision.Partition.value]
    change (price v.1 * (∑ T ∈ (blocks (lattice H)).families (outside m H P M v),
      ∑ c : Choice m H S T, cost c * f (v.1 ∪ assemble c))) / z = _
    rw [← packets_eq hc,h v hv hx,div_div_eq_mul_div]
    ring
  simp only [ite_eq_right hx,zero_div,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
