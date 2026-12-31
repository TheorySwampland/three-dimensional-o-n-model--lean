module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Kernel
public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Uniform

/-! For a tilted pair of axes, sum the posterior estimate over two arbitrary
sets. No estimate on the number of connected components of either set is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open Filter High Stiffness Stiffness.Mark
open LeeYang (mean)
open scoped InnerProductSpace

variable {N L b d : ℕ+}
variable {J : Torus L b d → Torus L b d → ℝ} {H : Torus L b d → SpinSpace N} {E : Axes N}
    {A B S U : Finset (Torus L b d)} {i j : Torus L b d} {r t u C D X P M : ℝ}
variable {h β : ℝ} {k : Fin N}
open Direction (north)
open Stiffness.Slab (torusKernel)
open FixedCenter.Large.Window (mean_sum)

def Damped (N L b d : ℕ+) (β h r ε : ℝ) : Prop :=
  ∀ v : SpinSpace N, ‖v‖ = 1 → (1:ℝ)/2 ≤ ⟪v,(north N).val⟫_ℝ →
    ∀ x y : Torus L b d, r-1 ≤ gap x y →
      mean (spinAction (net L b d β) (High.field N L b d h)) (fun σ =>
        covariance (net L b d β) (along v (High.field N L b d h))
          (fun i => |along v (vectors σ) i|) x y) ≤ ε

theorem net_nearest (L b d : ℕ+) (β : ℝ) : Nearest (net L b d β) := by
  have hc (n : ℕ+) (i j : Fin 3) :
      ((((Pi.single i 1 : Site) j : ℤ) : ZMod n.val)).valMinAbs.natAbs ≤ 1 := by
    by_cases he : j = i
    · simp only [he,Pi.single_eq_same,Int.cast_one,ZMod.valMinAbs_natAbs_eq_min]
      exact (min_le_left _ _).trans (by rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _)
    · simp [Pi.single_eq_of_ne he]
  have he (i : Fin 3) : separation (High.box L b d (Pi.single i 1)) ≤ 1 :=
    max_le (hc L i 0) (max_le (hc b i 1) (hc d i 2))
  intro x y hxy
  obtain ⟨i,hi|hi⟩ := High.J_ne hxy
  · rw [gap,hi,add_sub_cancel_left]
    exact_mod_cast he i
  · rw [gap_comm,gap,hi,add_sub_cancel_left]
    exact_mod_cast he i

theorem net_control (N L b d : ℕ+) (hβ : 0 ≤ β) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    Control (net L b d β) (High.field N L b d h) (6*β+1) := by
  refine ⟨High.J_symm _ _,High.J_nonneg hβ _,fun i => ?_,by positivity⟩
  simp only [net,High.J_sum,High.field,norm_smul,Real.norm_eq_abs,abs_of_nonneg hh,
    norm_eq_of_mem_sphere,mul_one]
  exact add_le_add le_rfl hh'

variable {ε : ℝ}

theorem Damped.loss_le (w : Damped N L b d β h r ε)
    (hc : (Fintype.card (Torus L b d) : ℝ) ≤ M) (he : 0 ≤ ε)
    {v : SpinSpace N} (hv : ‖v‖ = 1) (ht : (1:ℝ)/2 ≤ ⟪v,(north N).val⟫_ℝ)
    (ha : apart (r-1) A B) :
    mean (spinAction (net L b d β) (High.field N L b d h))
      (loss (net L b d β) (High.field N L b d h) v A B) ≤ M * (M * ε) := by
  let f (x y : Torus L b d) (σ : Torus L b d → Spin N) :=
    covariance (net L b d β) (along v (High.field N L b d h))
      (fun i => |along v (vectors σ) i|) x y
  have hf (x y) : Continuous (f x y) :=
    (continuous_covariance _ _ x y).comp (continuous_pi fun i =>
      ((continuous_apply i).comp ((continuous_along v).comp continuous_vectors)).abs)
  have hm (S : Finset (Torus L b d)) : (S.card:ℝ) ≤ M :=
    (Nat.cast_le.mpr (Finset.card_le_univ _)).trans hc
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans hc
  unfold loss
  rw [mean_sum continuous_spinAction A (fun x σ => ∑ y ∈ B, f x y σ)
    (fun x => continuous_finsetSum _ fun y _ => hf x y)]
  refine le_trans (b := ∑ _x ∈ A, M * ε) (Finset.sum_le_sum fun x hx => ?_) ?_
  · rw [mean_sum continuous_spinAction B (f x) (hf x)]
    refine le_trans (b := ∑ _y ∈ B, ε) (Finset.sum_le_sum fun y hy =>
      w v hv ht x y (ha _ hx _ hy)) ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hm B) he
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hm A) (mul_nonneg hM he)

theorem Damped.input (w : Damped N L b d β h r ε) (e : Rotated E k)
    (hβ : 0 ≤ β) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hc : (Fintype.card (Torus L b d) : ℝ) ≤ M) (he : 0 ≤ ε) :
    Input (net L b d β) (High.field N L b d h) E r (6*β+1) M (2*(M*(M*ε))) := by
  refine ⟨net_control _ _ _ _ hβ hh hh', net_nearest _ _ _ _, (Nat.cast_nonneg _).trans hc,?_⟩
  intro A B ha
  rw [penalty,LayerBridge.Capacity.mean_add _ (continuous_loss _ _ _ _ _)
    (continuous_loss _ _ _ _ _) continuous_spinAction,two_mul]
  exact add_le_add (w.loss_le hc he E.norm_q e.angles.2 ha)
    (w.loss_le hc he E.norm_p e.angles.1 ha)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
