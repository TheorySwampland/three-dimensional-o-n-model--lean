module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Finish.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Reserve
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The error field of the chosen clock already controls the last transfer. Reserve enough precision for its product with the full domain volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish

open Critical Filter Network MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Relay.Clock (Fund Budget)
open Real (exp)

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D A₀ C b₀ M σ H : ℝ} {m N j k B : ℕ} {a : Fund ν b D A₀ C b₀ B}

def target (m N : ℕ) (M H : ℝ) := M+H+3*(TreeJet.Layout.budget m N:ℝ)+7

theorem volume_price (t : Budget a.u k 2 2 σ) (ht : target m N M H ≤ t.M) (hM : 0 ≤ M)
    (hb : 0 ≤ H) (hj : 1 ≤ j) :
    M+3+4 ≤ t.M ∧ exp (-t.c*j)*exp (H*j) ≤ exp (-(M+3)*j) ∧
    ∀ d ≤ Layout.size m j, (d:ℝ)^3*(exp (-t.c*j)*exp (H*j)) ≤ 1 := by
  let u := t.fee 1 j hj
  have he : exp (-t.c*j) ≤ exp (-t.M*j) :=
    (le_mul_of_one_le_right u.small (one_le_pow₀ u.scale)).trans u.errors.reading
  have hz := Nat.cast_nonneg (α := ℝ) (TreeJet.Layout.budget m N)
  unfold target at ht
  refine ⟨by linarith only [ht,hz,hb],?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← add_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith only [ht,hz]) (Nat.cast_nonneg _)
  intro d hd
  have hd' := (Nat.cast_le (α := ℝ) |>.mpr hd).trans
    (Layout.size_bound (le_refl (TreeJet.Layout.budget m N)))
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 3)
    (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_natCast_mul,Nat.cast_ofNat,← Real.exp_add,← Real.exp_add,
    ← mul_assoc,← add_mul,← add_mul,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [ht,hM]) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish
end
