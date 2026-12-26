module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Jet.Difference

/-! Horizontal derivatives of any order preserve holomorphy along
curves and local uniform convergence of the two-parameter families. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch

open Filter

theorem jet_zero (F : Family) : jet 0 F = F := by
  funext p
  simp only [jet, iteratedDeriv_zero]

theorem jet_succ (k : ℕ) (F : Family) : jet (k + 1) F = jet 1 (jet k F) := by
  funext p
  simp only [jet, iteratedDeriv_succ, iteratedDeriv_zero]

theorem Entire.jet {F : Family} (h : Entire F) (k : ℕ) : Entire (Branch.jet k F) := by
  induction k with
  | zero => rwa [jet_zero]
  | succ k ih => rw [jet_succ]; exact entire_jet_one ih

theorem jet_tendsto {ι : Type*} {L : Filter ι} [L.NeBot] {F : ι → Family} {H : Family}
    (h : ∀ i, Entire (F i)) (hh : Entire H) (ht : TendstoLocallyUniformly F H L) (k : ℕ) :
    TendstoLocallyUniformly (fun i => jet k (F i)) (jet k H) L := by
  induction k with
  | zero => simpa only [jet_zero] using ht
  | succ k ih =>
    simpa only [← jet_succ] using
      jet_one_tendsto (F := fun i => jet k (F i)) (fun i => (h i).jet k) (hh.jet k) ih

theorem jet_affine {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (k : ℕ) :
    jet k (affine f g) = affine (iteratedDeriv k f) (iteratedDeriv k g) := by
  funext p
  unfold jet affine
  rw [iteratedDeriv_fun_add hf.contDiff.contDiffAt
    (contDiffAt_const.mul hg.contDiff.contDiffAt), iteratedDeriv_const_mul_field]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch
