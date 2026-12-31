module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Menu

/-! Read a local menu on a larger child table, multiplying by the
unmerged factors. The marginal here is unnormalized and is taken on
the original table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset
open Recovery.Letter (Word)
open scoped Classical

variable {A E U : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {m n r l : ℕ} {Q : E →L[ℝ] U}

structure Probe (A : Type) (m r n l : ℕ) where
  localize : Word A m → Word A n
  tail : Word A m → ℝ
  inside : ∀ w v, (∀ i : ↥(box m), i.val ∈ box (m-r) → w i = v i) →
    ∀ i : ↥(box n), i.val ∈ box (n-l) → localize w i = localize v i
  same : ∀ w v, (∀ i : ↥(box m), i.val ∈ box (m-r) → w i = v i) → tail w = tail v

namespace Probe

variable (f : Probe A m r n l)

def marginal (D : Word A m → ℝ) (v : Word A n) :=
  ∑ w, if f.localize w = v then D w * f.tail w else 0

theorem sum_marginal (D : Word A m → ℝ) (h : Word A n → ℝ) :
    ∑ v, f.marginal D v * h v = ∑ w, D w * (f.tail w * h (f.localize w)) := by
  simp only [marginal,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [mul_assoc]

def lift (M : Menu A n l Q) : Menu A m r Q where
  J := M.J
  right := M.right
  probe w := f.tail w • M.probe (f.localize w)
  inner w v h := by rw [f.same w v h,M.inner _ _ (f.inside w v h)]

theorem observe (M : Menu A n l Q) (D : Word A m → ℝ) (O : E →L[ℝ] ℝ)
    (h : ∀ y, ∑ v, f.marginal D v * M.probe v y = O (M.J y)) (y : U) :
    ∑ w, D w * (f.lift M).probe w y = O ((f.lift M).J y) :=
  (f.sum_marginal D (fun v => M.probe v y)).symm.trans (h y)

end Probe
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
