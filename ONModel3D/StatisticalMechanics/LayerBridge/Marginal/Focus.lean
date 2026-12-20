module

public import ONModel3D.StatisticalMechanics.LayerBridge.Marginal.Observe
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Wall
public import ONModel3D.StatisticalMechanics.FixedCenter.Concentration
import ONModel3D.StatisticalMechanics.BondTransform

/-! Concentration at fixed coordinates outside a common spin plane,
os/vector/patch.md, lines 58–67 and continuity/last-axis.md, lines 22–34. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal

open Filter MeasureTheory LeeYang Capacity
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
  (Residual Disc spinProj_apply)
open scoped Topology

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+}
    {a j : Fin N} {S : Finset I} {t : ℝ}

def peak (a j : Fin N) (S : Finset I) (t : ℝ) (τ σ : I → Spin N) : ℝ :=
  probe a j (fun i => t * indicator S i) (fun i k => (τ i).val k) σ

theorem peak_pos (a j : Fin N) (S : Finset I) (t : ℝ) (τ σ : I → Spin N) :
    0 < peak a j S t τ σ := probe_pos _ _ _ _ _

omit [Fintype I] in
private theorem indicator_nonneg (S : Finset I) (i : I) : 0 ≤ indicator S i :=
  ite_nonneg zero_le_one le_rfl

theorem continuous_peak (a j : Fin N) (S : Finset I) (ht : 0 ≤ t) (τ : I → Spin N) :
    Continuous (peak a j S t τ) :=
  continuous_probe a j (fun i => mul_nonneg ht (indicator_nonneg S i)) _

private def score (a j : Fin N) (S : Finset I) (τ σ : I → Spin N) : ℝ :=
  penalty a j (indicator S) (fun i k => (τ i).val k) σ

private theorem score_eq (a j : Fin N) (S : Finset I) (τ σ : I → Spin N) :
    score a j S τ σ =
      -(∑ i ∈ S, ∑ k ∈ (Finset.univ.erase a).erase j, ((σ i).val k - (τ i).val k)^2) := by
  simp [score, penalty, indicator, bias, ite_mul]

private theorem peak_eq (a j : Fin N) (S : Finset I) (t : ℝ) (τ σ : I → Spin N) :
    peak a j S t τ σ = Real.exp (t * score a j S τ σ) := by
  simp only [peak, probe, score, penalty, mul_neg, Finset.mul_sum, mul_assoc]

theorem observed_peak (a j : Fin N) (S : Finset I) (t : ℝ) (τ : I → Spin N) :
    Observed a j S (peak a j S t τ) := by
  intro σ σ' he
  rw [peak_eq, peak_eq, score_eq, score_eq]
  congr 3
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hk
  let r : Residual a j := ⟨k, (Finset.mem_erase.mp hk').1, hkj⟩
  have h : (σ i).val k = (σ' i).val k := by
    simpa only [spinProj_apply, r] using congrArg (fun u : Disc a j => u.val r) (he i hi)
  rw [h]

theorem tendsto_peak {V : (I → Spin N) → ℝ} (hV : Continuous V)
    (ho : Observed a j S V) (τ : I → Spin N) :
    Tendsto (fun t : ℝ => (∫ σ, peak a j S t τ σ * V σ ∂prior I N) /
      (∫ σ, peak a j S t τ σ ∂prior I N)) atTop (𝓝 (V τ)) := by
  have hc : Continuous (score a j S τ) :=
    (allowed_penalty a j (indicator_nonneg S) (fun i k => (τ i).val k)).admits.1
  have hz : score a j S τ τ = 0 := by simp [score_eq]
  have hm (σ : I → Spin N) : score a j S τ σ ≤ score a j S τ τ := by
    rw [hz, score_eq]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he (σ : I → Spin N) (hs : score a j S τ σ = score a j S τ τ) : V σ = V τ := by
    rw [hz, score_eq, neg_eq_zero] at hs
    refine ho σ τ fun i hi => Subtype.ext (PiLp.ext fun k => ?_)
    have hi' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hs i hi
    have hk : k.val ∈ (Finset.univ.erase a).erase j := by simp [k.property.1,k.property.2]
    have hk' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi' k.val hk
    rw [spinProj_apply, spinProj_apply]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hk')
  have ht := FixedCenter.tendsto_tilted_of_max (prior I N) hc hV hm he
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  simp only [integral_tilted, smul_eq_mul, div_mul_eq_mul_div, integral_div, peak_eq]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal
end
end
