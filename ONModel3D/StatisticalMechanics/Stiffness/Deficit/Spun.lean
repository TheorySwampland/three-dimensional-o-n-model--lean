module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pin
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Layer

/-! The rotated integral of a graph in a field along the axis. It is at least the
partition function, doubled couplings change the partition function by a
bounded factor, and fixing spins to the axis increases the quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory Filter PhaseDiagram
open LeeYang hiding source energy continuous_energy
open FixedCenter.Large.Plane (energy continuous_energy localRatio one_le_localRatio
  continuous_localRatio)
open Spectator (spun spun_eq_mean doubled le_doubled)
open Slab (act continuous_act pinnedMean twist_le_pinned)

section Graph

variable {I E K P : Type} [Fintype I] [Fintype E] [Fintype K] [Fintype P] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {β : ℝ}


theorem energy_eq_act (i : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) :
    energy i u v J h 0 = act i u v J h := by
  funext σ
  simp only [energy, act, Pi.zero_apply, add_zero]

/-- An imaginary rotation increases the partition function. -/
theorem partition_le_spun (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (t : E → ℝ) :
    partition (energy (N := N) i u v J h 0) ≤ spun i j u v J (energy i u v J h 0) t := by
  have hH : Continuous (energy (N := N) i u v J h 0) := continuous_energy continuous_const
  have h1 := LayerBridge.Capacity.mean_mono hH continuous_const
    (continuous_localRatio (a := i) (b := j) (u := u) (v := v) (J := J) (h := h) t)
      fun σ => one_le_localRatio hJ hh t σ
  rw [LayerBridge.Capacity.mean_const hH] at h1
  rw [spun_eq_mean (U := 0) hij hJ hh (fun _ _ => rfl) continuous_const]
  exact le_mul_of_one_le_left (LeeYang.partition_pos hH).le h1

theorem partition_doubled_le (hβ : 0 ≤ β) (D : Finset E) :
    partition (energy (N := N) i u v (doubled D fun _ => β) h 0) ≤
      Real.exp (β * D.card) * partition (energy (N := N) i u v (fun _ => β) h 0) := by
  classical
  have hH (J : E → ℝ) : Continuous (energy (N := N) i u v J h 0) :=
    continuous_energy continuous_const
  have hb (σ : I → Spin N) : energy i u v (doubled D fun _ => β) h 0 σ ≤
      β * D.card + energy i u v (fun _ => β) h 0 σ := by
    have h1 : LayerBridge.Capacity.exchange u v (doubled D fun _ => β) σ ≤
        β * D.card + LayerBridge.Capacity.exchange u v (fun _ => β) σ := by
      have h2 : β * (D.card : ℝ) = ∑ e, if e ∈ D then β else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h2, LayerBridge.Capacity.exchange, LayerBridge.Capacity.exchange, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have h3 := (abs_le.mp (FixedCenter.Large.Cylinder.inner_mem (σ (u e)) (σ (v e)))).2
      rw [doubled]
      split_ifs
      · have h4 := mul_le_mul_of_nonneg_left h3 hβ
        linarith only [h4]
      · linarith only
    simp only [energy, Pi.zero_apply]
    linarith only [h1]
  refine (integral_mono ((hH _).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((((hH _).rexp.const_mul (Real.exp (β * D.card))).integrable_of_hasCompactSupport
      (.of_compactSpace _))) fun σ => ?_).trans_eq (integral_const_mul _ _)
  dsimp only
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (hb σ)

theorem spun_le_pinned (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (e : K ⊕ P ≃ I) (t : E → ℝ) :
    spun i j u v J (energy (N := N) i u v J h 0) t ≤
      pinnedMean e i (act i u v J h) (fun σ => (Complex.exp
        (FixedCenter.Large.twist u v J i j t σ)).re) * partition (energy (N := N) i u v J h 0) := by
  have h1 := twist_le_pinned (N := N) (u := u) (v := v) h3 h4 hij hJ hh e t
  have hp : 0 < partition (act (N := N) i u v J h) := LeeYang.partition_pos (continuous_act _ _ _ _ _)
  rw [mean, div_le_iff₀ hp] at h1
  rw [energy_eq_act]
  refine le_trans (le_of_eq ?_) h1
  have hc : Continuous fun σ : I → Spin N => Complex.exp (FixedCenter.Large.twist u v J i j t σ) *
      (Real.exp (act i u v J h σ) : ℂ) :=
    (FixedCenter.Large.Plane.continuous_twist _).cexp.mul
      (Complex.continuous_ofReal.comp (continuous_act _ _ _ _ _).rexp)
  refine (integral_re (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm.trans
    (integral_congr_ae (ae_of_all _ fun σ => ?_))
  exact Complex.re_mul_ofReal _ _

end Graph

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
