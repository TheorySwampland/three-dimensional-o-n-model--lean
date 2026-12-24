module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Limit

/-! A fixed source kept by the half-coupling comparison has strictly
positive mass, even after sending the box to the entire lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram XY XY.Current Arm
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (beta_pos)

variable {β : ℝ}

private theorem mul_pos_free (hβ : 0 ≤ β) {p q : Charge Site}
    (hp : 0 < readCharge (freeState β) p) (hq : 0 < readCharge (freeState β) q) :
    0 < readCharge (freeState β) (p*q) := by
  have ht := tendsto_full (β := betaChi) ∅ hβ
  have h : readCharge (freeState β) p ^ 2 * readCharge (freeState β) q ^ 2 ≤
      readCharge (freeState β) (p*q) * readCharge (freeState β) (q/p) := by
    refine le_of_tendsto_of_tendsto (((ht p).pow 2).mul ((ht q).pow 2))
      ((ht _).mul (ht _)) (Eventually.of_forall fun n => ?_)
    simp only [map_mul,map_div]
    exact fourier_pair_le _ (fun _ => hβ) _ _
  exact pos_of_mul_pos_left ((mul_pos (pow_pos hp 2) (pow_pos hq 2)).trans_le h)
    ((Dipole.local_charge _).nonneg hβ)

theorem neutral_pos (hβ : 0 < β) (P N : List Site) (h : P.length = N.length) :
    0 < readCharge (freeState β) (labels P / labels N) := by
  induction P generalizing N with
  | nil =>
    have hn : N = [] := List.length_eq_zero_iff.mp h.symm
    rw [hn,labels_nil,div_one,readCharge_one]
    exact zero_lt_one
  | cons x P ih =>
    cases N with
    | nil => simp at h
    | cons y N =>
      rw [labels_cons,labels_cons,← div_mul_div_comm]
      exact mul_pos_free hβ.le ((spinTwoPoint_pos hβ (y-x)).trans_eq
        (freeState_dipole hβ.le x y).symm) (ih N (by simpa using h))

theorem sector_pos [IsBoundaryPhase β] (L : Finset LatticeBond) (m : Counts L) :
    0 < weakened β (freeState β) L (sector L m) := by
  obtain ⟨P,N,he,hp,hn,_⟩ := sector_labels m
  rw [he]
  exact (mul_pos (neutral_pos (half_pos beta_pos) P N (hp.trans hn.symm))
    (vacuum_pos L)).trans_le (lower_temperature L _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
