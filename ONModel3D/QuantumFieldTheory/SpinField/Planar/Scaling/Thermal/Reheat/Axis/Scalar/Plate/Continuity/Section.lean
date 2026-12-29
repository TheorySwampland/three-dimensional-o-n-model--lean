module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! A section is approximable when one finite probe combination
approximates it throughout a neighborhood of each point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Filter
open scoped Topology

variable {X ι : Type*} [TopologicalSpace X]
  {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]

def Approximable (V : ∀ x, ι → H x) (U : ∀ x, H x) : Prop :=
  ∀ (x : X) (ε : ℝ), 0 < ε → ∃ a : ι →₀ ℂ,
    ∀ᶠ y in 𝓝 x, ‖U y - Finsupp.linearCombination ℂ (V y) a‖ ≤ ε

namespace Approximable

variable {V : ∀ x, ι → H x} {U W : ∀ x, H x}

theorem zero : Approximable V (fun x => (0 : H x)) := by
  intro x ε hε
  refine ⟨0, Eventually.of_forall fun y => ?_⟩
  simpa only [map_zero, sub_zero, norm_zero] using hε.le

theorem add (hU : Approximable V U) (hW : Approximable V W) :
    Approximable V (fun x => U x + W x) := by
  intro x ε hε
  obtain ⟨a,ha⟩ := hU x (ε/2) (half_pos hε)
  obtain ⟨b,hb⟩ := hW x (ε/2) (half_pos hε)
  refine ⟨a+b, ?_⟩
  filter_upwards [ha,hb] with y hay hby
  let L := Finsupp.linearCombination ℂ (V y)
  change ‖U y + W y - L (a+b)‖ ≤ ε
  rw [map_add, show U y + W y - (L a + L b) = (U y - L a) + (W y - L b) by abel]
  exact (norm_add_le ..).trans (by linarith only [hay,hby])

theorem sub (hU : Approximable V U) (hW : Approximable V W) :
    Approximable V (fun x => U x - W x) := by
  intro x ε hε
  obtain ⟨a,ha⟩ := hU x (ε/2) (half_pos hε)
  obtain ⟨b,hb⟩ := hW x (ε/2) (half_pos hε)
  refine ⟨a-b, ?_⟩
  filter_upwards [ha,hb] with y hay hby
  let L := Finsupp.linearCombination ℂ (V y)
  change ‖U y - W y - L (a-b)‖ ≤ ε
  rw [map_sub, show U y - W y - (L a - L b) = (U y - L a) - (W y - L b) by abel]
  exact (norm_sub_le ..).trans (by linarith only [hay,hby])

theorem smul (hU : Approximable V U) (c : ℂ) :
    Approximable V (fun x => c • U x) := by
  intro x ε hε
  have hc : 0 < ‖c‖+1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  obtain ⟨a,ha⟩ := hU x (ε/(‖c‖+1)) (div_pos hε hc)
  refine ⟨c • a, ha.mono fun y hy => ?_⟩
  rw [map_smul, ← smul_sub, norm_smul]
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) hy (norm_nonneg _) hc.le).trans_eq
    (mul_div_cancel₀ ε hc.ne')

theorem sum {κ : Type*} (s : Finset κ) {u : κ → ∀ x, H x}
    (h : ∀ i ∈ s, Approximable V (u i)) :
    Approximable V (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (V := V))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem of_uniform (h : ∀ ε > (0:ℝ), ∃ W : ∀ x, H x,
    Approximable V W ∧ ∀ x, ‖U x-W x‖ ≤ ε) : Approximable V U := by
  intro x ε hε
  obtain ⟨W,hW,hUW⟩ := h (ε/2) (half_pos hε)
  obtain ⟨a,ha⟩ := hW x (ε/2) (half_pos hε)
  refine ⟨a,ha.mono fun y hy => ?_⟩
  let z := Finsupp.linearCombination ℂ (V y) a
  change ‖U y-z‖ ≤ ε
  rw [← sub_add_sub_cancel (U y) (W y) z]
  exact (norm_add_le ..).trans (by linarith only [hUW y,hy])

end Approximable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
