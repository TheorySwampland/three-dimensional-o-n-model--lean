module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Cut.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Polynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The norm of a formal inverse is uniformly bounded on the larger disk. The reading of the matrix itself is linear in the ordinary readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate

open Filter Finset Real WordJet PowerSeries
open Meet.Graph (Entries)
open Cut.Wall (feeAt fee_ge_one)
open scoped Classical Topology

variable {α β κ : Type} [Fintype κ] [DecidableEq κ] {W : Cut.Wall α β κ}
    {L k : ℕ} {H K M : ℝ} {p : Read.Budget k}
    {f g : Multiset α → Direction}
local notation "n" => (Fintype.card κ : ℝ)

omit [Fintype κ] [DecidableEq κ] in
theorem seen_matrix (W : Cut.Wall α β κ) (f : Multiset α → Direction) (p : Read.Budget k) :
    seen p (W.matrix C f) = W.matrix (RingHom.id ℝ) (fun w => Read.value k p.t (f w)) := by
  ext i j
  simp only [seen,Matrix.map_apply,Cut.Wall.matrix,Matrix.of_apply,Cut.Program.mean,
    Read.sum,Read.scalar,RingHom.id_apply]

theorem at_radius (hw : W.Bounded L H) (hs : W.Stable f)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hr : 0 ≤ p.radius) (hu : p.radius ≤ 1)
    (hh : p.radius*M*feeAt κ L H K ≤ 1)
    (hf : W.Checks (fun w => testNorm k 1 (f w) ≤ M*K^(w.card+1))) :
    Entries (testNorm k p.radius) (Arm.inverse (W.matrix C f)) 8 := by
  have h₁ := hw.matrix (N := testNorm k 1) (e := C) hK hM
    (fun x => by simp [testNorm]) hf
  have h₂ : n^2*4*(p.radius*(M*Cut.Wall.cost L H K)) ≤ 1/2 := by
    unfold feeAt at hh
    linarith only [hh,mul_nonneg hr hM]
  simpa only [show (2:ℝ)*4 = 8 by norm_num] using
    Arm.inverse_at hs.2.1 hs.2.2 h₁ hr hu h₂

def price (κ : Type) [Fintype κ] (L : ℕ) (H K K' : ℝ) :=
  (Fintype.card κ:ℝ)^2 * 8^2 * (2*(2*Cut.Wall.cost L H K)+Cut.Wall.cost L H K')

theorem change {K' : ℝ} (hK' : 1 ≤ K') (hw : W.Bounded L H) (hs : W.Stable f) (ht : W.Stable g)
    (hK : 1 ≤ K)
    (hf : W.Checks (fun w => testNorm k p.radius (f w) ≤ 2*K^(w.card+1)))
    (hg : W.Checks (fun w => testNorm k p.radius (g w) ≤ 2*K^(w.card+1)))
    (hu : Entries (testNorm k p.radius) (Arm.inverse (W.matrix C f)) 8)
    (hv : Entries (testNorm k p.radius) (Arm.inverse (W.matrix C g)) 8)
    (he : W.Checks (fun w => |Read.value k p.t (f w) - Read.value k p.t (g w)| ≤
      p.E*K'^(w.card+1))) :
    Entries realNorm (seen p (Arm.inverse (W.matrix C f)) - seen p (Arm.inverse (W.matrix C g)))
      (p.E*price κ L H K K') := by
  have h₁ := hw.matrix (N := testNorm k p.radius) (e := C) hK (by norm_num : (0:ℝ) ≤ 2)
    (fun x => by simp [testNorm]) hf
  have h₂ := hw.matrix (N := testNorm k p.radius) (e := C) hK (by norm_num : (0:ℝ) ≤ 2)
    (fun x => by simp [testNorm]) hg
  refine inverse ht.1 (mul_eq_one_comm.mp hs.1) h₂ h₁ hv hu
    (W := Cut.Wall.cost L H K') ?_
  rw [seen_matrix,seen_matrix,Cut.Wall.matrix_sub]
  refine hw.matrix hK' p.nonneg (fun x => realNorm_eq x) ?_
  intro i j z
  rw [realNorm_eq,abs_sub_comm]
  exact he i j z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate
end
