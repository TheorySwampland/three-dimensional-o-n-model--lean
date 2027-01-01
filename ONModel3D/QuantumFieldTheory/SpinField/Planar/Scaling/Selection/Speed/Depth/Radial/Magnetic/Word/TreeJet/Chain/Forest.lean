module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Chain.Segment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single additive allowance covers every branch error once the graph size has been restricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Network Network.Diagram
open Filter Finset Real WordJet PowerSeries
open Arm (Rate Segment Split bill total)
open scoped Classical Topology

variable {s : Shape} {A B θ η : ℝ} {x : Data s}
    {T C r D z q H M ε c δ L : ℝ} {a : Rate} {m n j k : ℕ}

variable {w p : Branch s → ℕ → ℝ}

def tail (i : Branch s) := Forest.length i - 1

def output (L : ℝ) (w p : Branch s → ℕ → ℝ) (i : Branch s) :=
  price L (w i) (p i) (tail i)

def localCost (A B : ℝ) (x : Data s) (L C : ℝ)
    (w p : Branch s → ℕ → ℝ) (i : Branch s) :=
  let S := Forest.children A B x univ (some i)
  C^S.card * ∏ j ∈ S, output L w p j

def rootCost (A B : ℝ) (x : Data s) (L C : ℝ)
    (w p : Branch s → ℕ → ℝ) :=
  let S := Forest.roots A B x univ
  C^S.card * ∏ j ∈ S, output L w p j

structure Prices (A B : ℝ) (x : Data s) (a : Rate) (L M ε η z : ℝ)
    (w p : Branch s → ℕ → ℝ) : Prop where
  branch : ∀ i, Control a.q M ε η (localCost A B x L a.C w p i) (tail i) (w i) (p i)
  root : z ≤ M*rootCost A B x L a.C w p + η


theorem Prices.split (h : Prices A B x a L M ε η z w p)
    (hb : Balance a L M ε) (hη : 0 ≤ η) :
    Nonempty (Split A B x a.q a.r a.T a.C a.D ((1+L)*η) z) := by
  have hl := zero_le_one.trans hb.multiple
  have hc := zero_le_one.trans a.edge
  have hv (i : Branch s) : 0 ≤ output L w p i := (h.branch i).nonneg hl _
  have hu (i : Branch s) (d : ℝ) (hd : 1 ≤ d) :
      1 ≤ bill A B x a.T a.C d (fun _ => 1) i := by
    simp only [bill,prod_const_one,mul_one]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le a.merge (one_le_pow₀ hd)) (one_le_pow₀ a.edge)
  refine ⟨⟨output L w p,fun _ => 1,hv,fun _ => zero_le_one,
    fun i => hu i _ (one_le_mul_of_one_le_of_one_le (by norm_num) a.uniform),
    fun i => ?_,h.root.trans (add_le_add ?_ ?_)⟩⟩
  · have hz : 0 ≤ localCost A B x L a.C w p i :=
      mul_nonneg (pow_nonneg hc _) (prod_nonneg fun j _ => hv j)
    have he : a.T*localCost A B x L a.C w p i = bill A B x a.T a.C 1 (output L w p) i := by
      simp only [localCost,bill,one_pow,mul_one,mul_assoc]
    have hh := (h.branch i).segment hb hz hη (hu i 1 le_rfl)
    rw [he] at hh
    exact ⟨_,hh,by rw [pow_zero,one_mul]; exact le_rfl⟩
  · have hz : 0 ≤ rootCost A B x L a.C w p :=
      mul_nonneg (pow_nonneg hc _) (prod_nonneg fun j _ => hv j)
    exact (mul_le_mul_of_nonneg_right hb.mass hz).trans_eq (by simp [rootCost,total,mul_assoc])
  · have ht : 1 ≤ total A B x a.T a.C (fun _ => 1) := by
      simp only [total,prod_const_one,mul_one]
      exact one_le_mul_of_one_le_of_one_le a.merge (one_le_pow₀ a.edge)
    rw [mul_right_comm]
    exact le_mul_of_one_le_left hη (one_le_mul_of_one_le_of_one_le hb.scale ht)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
