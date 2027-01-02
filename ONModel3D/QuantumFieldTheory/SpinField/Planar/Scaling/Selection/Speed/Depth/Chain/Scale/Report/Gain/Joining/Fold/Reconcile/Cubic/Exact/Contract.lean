module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Inverse

/-! Reindex the two ends of a contraction simultaneously. The change of basis
acts on its test column and on its output vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact

open Finset WordJet
open scoped Matrix

variable {J E κ : Type} [CommRing J] [AddCommGroup E] [Module J E] [Fintype κ] [DecidableEq κ]
    {T : Matrix κ κ J}

theorem cancel (h : T * Tᵀ = 1) (u : κ → J) (v : κ → E) :
    ∑ i, (Tᵀ *ᵥ u) i • (∑ m, T m i • v m) = ∑ m, u m • v m := by
  have hv : T *ᵥ (Tᵀ *ᵥ u) = u := by rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  simp only [Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  have he : (∑ i, T m i * (Tᵀ *ᵥ u) i) = u m := congrFun hv m
  rw [← he,Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,mul_smul]

theorem contract (h : T * Tᵀ = 1) (G : Matrix κ κ J) (u : κ → J) (v : κ → E) :
    ∑ i, (∑ j, (Tᵀ * G * T) i j * ∑ n, T n j * u n) • (∑ m, T m i • v m) =
      ∑ i, (∑ j, G i j * u j) • v i := by
  have hv : (Tᵀ * G * T) *ᵥ (Tᵀ *ᵥ u) = Tᵀ *ᵥ (G *ᵥ u) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,mul_assoc,h,mul_one]
  change (∑ i, ((Tᵀ * G * T) *ᵥ (Tᵀ *ᵥ u)) i • (∑ m, T m i • v m)) = _
  rw [hv]
  exact cancel h _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact
end
