module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two inverse factors of a changed gate have bounded entries on a common disk. Only the central matrix receives the cylinder error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Real WordJet PowerSeries
open Meet.Graph (Entries)
open Cut.Wall (feeAt fee_ge_one)
open scoped Classical Topology

variable {α β κ : Type} [Fintype κ] [DecidableEq κ] {W : Cut.Wall α β κ}
    {L k : ℕ} {H K M η : ℝ} {f g : Multiset α → Direction}
local notation "n" => (Fintype.card κ : ℝ)

def price (κ : Type) [Fintype κ] (L : ℕ) (H K : ℝ) :=
  (Fintype.card κ:ℝ)^2 * 8^2 * Cut.Wall.cost L H K

theorem wall_bound (hw : W.Bounded L H) (hs : W.Stable f)
    (hK : 1 ≤ K) (hM : 1 ≤ M) (he : 0 ≤ η)
    (hf : W.Checks (fun w => testNorm k 1 (f w) ≤ M*K^(w.card+1)))
    (hg : W.Checks (fun w => testNorm k 1 (g w) ≤ η)) :
    let a := M*feeAt κ L H K
    Entries (testNorm k a⁻¹) (Arm.inverse (W.matrix C f)) 8 ∧
    Entries (testNorm k a⁻¹) (gate W f g) (η*price κ L H K) := by
  intro a
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le hM (fee_ge_one L H hK)
  have hp := zero_lt_one.trans_le ha
  have h₁ := hw.matrix (N := testNorm k 1) (e := C) hK (zero_le_one.trans hM)
    (fun x => by simp [testNorm]) hf
  have h₂ : n^2*4*(a⁻¹*(M*Cut.Wall.cost L H K)) ≤ 1/2 := by
    rw [mul_left_comm,inv_mul_le_iff₀ hp]
    unfold a feeAt
    linarith only [hM]
  have hu := Arm.inverse_at hs.2.1 hs.2.2 h₁ (inv_pos.mpr hp).le (inv_le_one_of_one_le₀ ha) h₂
  rw [show (2:ℝ)*4 = 8 by norm_num] at hu
  have hd : Entries (testNorm k a⁻¹) (W.matrix C g) (η*Cut.Wall.cost L H K) := by
    refine hw.matrix hK he (fun x => by simp [testNorm]) ?_
    exact fun i j z => ((Cut.Program.contract _ ha).trans (hg i j z)).trans
      (le_mul_of_one_le_right he (one_le_pow₀ hK))
  refine ⟨hu,fun i j => ?_⟩
  rw [gate,Matrix.neg_apply,map_neg_eq_map]
  exact (((hu.mul hd).mul hu) i j).trans_eq (by unfold price; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
