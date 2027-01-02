module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.First
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Carry a volume-weighted first moment through one conditional prediction. The volume change is paid once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ] {V : Finset Site}
    {Q : Model (↥V → A)} {P : Panel (↥V → A)}
    {S : System (↥V → A) κ} {d : Fee κ} {i j m n k : ℕ}
    {r w c e z c' e' z' B R M : ℝ}
    {X Y : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {T : Panel (↥V → A)} {δ η u v : ℝ}

theorem step (h : Output Q P k r w X c e z)
    (hs : P.region ⊆ T.region) (hp : Passage Q k r δ η T.region T.kernel P.kernel)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (he : 0 ≤ η)
    (hM : 0 ≤ M) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : v ≤ u*w)
    (hr : ∀ f, (∀ o, testNorm k r (f o) ≤ c) →
      T.charge.mean (Q.average T.kernel P.kernel (fun i => testNorm k r (f i))) ≤
        M*P.charge.mass k r f + η*c) :
    Output Q T k r v X (3*c) (e+η*c) (3*(u*(M*z)+v*(η*c))) := by
  obtain ⟨f,hf,hm⟩ := h
  refine ⟨_,(hf.mono hs le_rfl le_rfl).advance hp hd hd' he,?_⟩
  let y := Q.average T.kernel P.kernel (fun i => testNorm k r (f i))
  have hy : T.charge.mean (fun i => 3*y i) = 3*T.charge.mean y := by
    simp only [Scalar.Charge.mean,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  have ht := T.charge.mean_mono (fun i =>
    Scalar.mean_projection (Q := Q) (T := T.kernel) (P := P.kernel) (r := r) (k := k) hd hd' f i)
  refine (mul_le_mul_of_nonneg_left (ht.trans (hy.trans_le
    (mul_le_mul_of_nonneg_left (hr f hf.bound) (by norm_num)))) hv).trans ?_
  rw [mul_left_comm v,mul_add v]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)
  refine (mul_le_mul_of_nonneg_right hw (mul_nonneg hM (P.charge.mass_pos ..))).trans ?_
  rw [mul_assoc,mul_left_comm w]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hM) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish
end
