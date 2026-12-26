module

public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Tilt
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Wave

/-! Phase Rayleigh monotonicity for a planar spin system. The second-order
coefficient of the imaginary shift is recovered from the upper and lower
Taylor bounds on its partition ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray

open Filter
open scoped Topology
open FixedCenter.Large (curvature)
open Stiffness.Spectator (curvature_le_spun exists_spun_upper curvature_smul)
open Stiffness.Slab (act continuous_act profile_curvature)

theorem leading {a b C : ℝ}
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 → 1 + s ^ 2 * a / 2 ≤ 1 + s ^ 2 * b / 2 + s ^ 4 * C) :
    a ≤ b := by
  have hlim : Tendsto (fun s : ℝ => b + 2 * s ^ 2 * C) (𝓝[>] 0) (𝓝 b) := by
    have hc : Continuous fun s : ℝ => b + 2 * s ^ 2 * C := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with s hs hs'
  have hs0 : 0 < s := hs
  have hs1 : s < 1 := hs'
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hs0)).mp
  linarith only [h s hs0 hs1.le]

variable {V E : Type} [Fintype V] [Fintype E] (u v : E → V)
  {J A : E → ℝ} {w w' : V → ℝ}

theorem curvature_mono (hJ : ∀ e, 0 ≤ J e) (hA : ∀ e, J e ≤ A e) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, w x ≤ w' x) (a : E → ℝ) :
    curvature (N := 2) u v J 0 1 (act 0 u v J w) a ≤
      curvature (N := 2) u v A 0 1 (act 0 u v A w') a := by
  have hA' (e : E) : 0 ≤ A e := (hJ e).trans (hA e)
  have hw0 (x : V) : 0 ≤ w' x := (hw x).trans (hw' x)
  have hH := continuous_act (N := 2) 0 u v A w'
  obtain ⟨C, _, hupper⟩ := exists_spun_upper (u := u) (v := v) axes hA' hH a
  apply leading (C := C)
  intro s hs hs'
  have hl := curvature_le_spun (u := u) (v := v) (U := 0) axes hJ hw (fun _ _ => rfl)
    continuous_const (fun e => s * a e)
  rw [energy_eq, curvature_smul, spun_eq u v hJ hw] at hl
  have hu := hupper s hs.le hs'
  rw [spun_eq u v hA' hw0] at hu
  have h1 := LeeYang.partition_pos (continuous_act (N := 2) 0 u v J w)
  have h2 := LeeYang.partition_pos hH
  exact ((mul_le_mul_iff_right₀ h1).mp hl).trans ((tilt_mono u v hJ hA hw hw' _).trans
    ((mul_le_mul_iff_right₀ h2).mp hu))

variable [DecidableEq V]

theorem form_eq (J : E → ℝ) (w f : V → ℝ) :
    form (T u v J w) w f =
      2 * curvature (N := 2) u v J 0 1 (act 0 u v J w) (fun e => f (v e) - f (u e)) := by
  rw [profile_curvature axes]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

/-- The quadratic phase response increases with the couplings and the field. -/
theorem mono (hJ : ∀ e, 0 ≤ J e) (hA : ∀ e, J e ≤ A e) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, w x ≤ w' x) (f : V → ℝ) :
    form (T u v J w) w f ≤ form (T u v A w') w' f := by
  rw [form_eq, form_eq]
  exact mul_le_mul_of_nonneg_left (curvature_mono u v hJ hA hw hw' _) zero_le_two

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray
end
