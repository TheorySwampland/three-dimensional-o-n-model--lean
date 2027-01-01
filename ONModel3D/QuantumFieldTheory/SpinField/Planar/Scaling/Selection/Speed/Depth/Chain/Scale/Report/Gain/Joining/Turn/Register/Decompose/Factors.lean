module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Marked

/-! Split a real partition with independent near and far marks, without changing its denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Acceleration.Register (Geometry lattice)
open Translation.Packet (packets packets_eq)
open Translation.Vacuum (distant)
open Precision.Partition (Region Objects Grouped payment extract normalize value)
open scoped Classical

variable {m : ℕ} {H r u δ z : ℝ}
    {S P D V T : Objects} {M : Region}
    {Q E F : Region → Type} [∀ X, Fintype (Q X)]
    [∀ X, NormedAddCommGroup (E X)] [∀ X, NormedSpace ℝ (E X)]
    [∀ X, NormedAddCommGroup (F X)] [∀ X, NormedSpace ℝ (F X)]


def outside (m : ℕ) (H : ℝ) (P : Objects) (M : Region) (v : Marked) :=
  distant (lattice H) P (M ∪ output m v.2)

def Factors (m : ℕ) (H : ℝ) (S D P : Objects) (M : Region)
    (f : Objects → ℝ) (d : ∀ X, Q X → E X) (p : Assembly F m H S)
    (b : ∀ V T, Grouped Q E F V T) :=
  ∀ v ∈ attached m H S M, v.1 ∈ packets H D →
    ∀ T ∈ packets H (outside m H P M v), ∀ c : Choice m H S T,
      cost c * f (v.1 ∪ assemble c) = b v.1 T (fun X => d X.val) (fun Y => p Y.val (c Y))

variable {f : Objects → ℝ} {d : ∀ X, Q X → E X} {p : Assembly F m H S}
    {b : ∀ V T, Grouped Q E F V T}

theorem factors_of_raw (h : ∀ v ∈ attached m H S M, v.1 ∈ packets H D →
    ∀ T ∈ packets H (outside m H P M v), ∀ c : Choice m H S T,
      f (v.1 ∪ assemble c) = b v.1 T (fun X => d X.val) (fun Y => p Y.val (c Y))) :
    Factors m H S D P M f d (priced p) b := by
  intro v hv hx T hT c
  rw [charge_choice,h v hv hx T hT c]

theorem Factors.split (h : Factors m H S D P M f d p b)
    (g : Geometry m H r u δ) (hp : ∀ X ∈ P, Precision.Count.Connected H X)
    (hi : Includes m H S P) (hd : D ⊆ S) (he : Available m H S D M) :
    Precision.Partition.value H D z f =
      ∑ v ∈ attached m H S M, price v.1 * ((∏ X ∈ v.1, payment d X) *
        if v.1 ∈ packets H D then Precision.Partition.value H (outside m H P M v) z (fun T => reading (b v.1 T) d p)
        else 0) := by
  rw [Precision.Partition.value,marked g hi hd he,sum_div]
  refine sum_congr rfl fun v hv => ?_
  by_cases hx : v.1 ∈ packets H D
  · have hc : ∀ X ∈ outside m H P M v, Precision.Count.Connected H X :=
      fun X hX => hp _ (mem_filter.mp hX).1
    rw [ite_eq_left hx,ite_eq_left hx,Precision.Partition.value,smul_eq_mul,mul_div_assoc]
    refine congrArg (price v.1 * ·) ?_
    rw [← mul_div_assoc,mul_sum]
    refine congrArg (· / z) ?_
    rw [packets_eq hc]
    refine sum_congr rfl fun T hT => ?_
    have hh : T ∈ packets H (outside m H P M v) := by rw [packets_eq hc]; exact hT
    exact (sum_congr rfl fun c _ => h v hv hx T hh c).trans (sum_reading _ _ _)
  simp only [ite_eq_right hx,zero_div,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
