module

public import ONModel3D.StatisticalMechanics.Susceptibility.Field

/-! Global rotation and comparison with the transverse two-point function in a frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

open LeeYang ExternalField.Decay
open Stiffness.Slab (profile)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

/-- The real part of a product of positive unit charges. -/
def charge (i j : Fin N) (l : List V) (σ : V → Spin N) : ℝ :=
  ((l.map fun x => ((σ x).val i : ℂ) + Complex.I * (σ x).val j).prod).re

theorem continuous_action (f : V → ℝ) : Continuous (A.action f) :=
  continuous_graphAction _ _ _ _ _

omit [Fintype V] in
theorem free (f : V → ℝ) (x : V) : (A.w + profile A.i f) x A.j = 0 := by
  simp [profile, A.ij.symm, A.free_j]

theorem admits (f : V → ℝ) : LeeYang.Admits A.j (A.action f) :=
  admits_graphAction _ _ A.ferro (free A f) (fun _ _ => le_rfl) (fun _ => rfl)

theorem T_comm (f : V → ℝ) (x y : V) : A.T f x y = A.T f y x := by
  simp only [Frame.T, mul_comm]

theorem T_nonneg (f : V → ℝ) (x y : V) : 0 ≤ A.T f x y :=
  pair_nonneg A.ferro (free A f) (fun _ => rfl) x y

theorem K_nonneg (x y : V) : 0 ≤ A.K x y := T_nonneg A 0 x y

theorem ward (f : V → ℝ) (x : V) : A.m f x = ∑ y, f y * A.T f x y := by
  have hd := ExternalField.Decay.ward (f := fun _ => 1) (u := A.u) (v := A.v) (J := A.J)
    A.ij.symm (free A f) (A := 0) (fun _ => rfl) x
  have hc (σ : V → Spin N) :
      LayerBridge.Capacity.current A.u A.v A.J A.j A.i (fun _ => 1) σ = 0 := by
    simp [LayerBridge.Capacity.current]
  simp only [hc, neg_zero, zero_add, one_mul] at hd
  rw [Frame.m, Frame.action, hd, mean_torque]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [T_comm A f x y]
  simp [A.free_i, profile, Frame.T, Frame.action, pair]

theorem m_nonneg (hf : ∀ x, 0 ≤ f x) (x : V) : 0 ≤ A.m f x := by
  rw [ward]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (T_nonneg A f x y)

theorem cov_le (f : V → ℝ) (x y : V) :
    |covariance (A.action f) (fun σ => (σ x).val A.i) (fun σ => (σ y).val A.i)| ≤ A.T f x y :=
  covariance_le_pair A.ferro (free A f) (fun _ _ => le_rfl) (fun _ => rfl)
    A.ij.symm A.ij.symm x y

theorem defect_nonneg (f : V → ℝ) (x y : V) : 0 ≤ A.defect f x y :=
  sub_nonneg.mpr (abs_le.mp (cov_le A f x y)).2

theorem defect_le_double (f : V → ℝ) (x y : V) : A.defect f x y ≤ 2 * A.T f x y := by
  have h := (abs_le.mp (cov_le A f x y)).1
  unfold LeeYang.covariance at h
  unfold Frame.defect Frame.m
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
