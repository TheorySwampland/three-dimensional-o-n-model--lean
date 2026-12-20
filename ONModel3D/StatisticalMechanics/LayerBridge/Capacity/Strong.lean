module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Deviation
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Jensen
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Ratio
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Isolate

/-! The large-field comparison with a pinned separating surface. Only
the one-site deviation needs to tend to zero after division by area,
ising-ii/center.md, lines 37–44 and os/vector/bridge.md, lines 40–48. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Filter
open scoped Topology

open MeasureTheory LeeYang
open PhaseDiagram
open PhaseDiagram.Infrared (Generator planeGenerator)
open PhaseDiagram.Length (pole)
open scoped InnerProductSpace

variable {I E : Type*} {N : ℕ+} {a j : Fin N} {r f g : I → ℝ} {s t : ℝ}
    {H U : (I → Spin N) → ℝ}

variable [Fintype I] [DecidableEq I] [Fintype E] {S D : Finset I}
    {u v : E → I} {J : E → ℝ} {V : (I → Spin N) → ℝ} {B M : ℝ}

omit [DecidableEq I] in
theorem mean_deviation_sum (hH : Continuous H) (j : Fin N) (S : Finset I)
    {c : ℝ} (h : ∀ i ∈ S, mean H (fun σ => deviation j (σ i)) ≤ c)
    (hB : 0 ≤ B) :
    mean H (fun σ => B * ∑ i ∈ S, deviation j (σ i)) ≤ B * S.card * c := by
  rw [mean_const_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [show (S.card:ℝ) * c = ∑ _i ∈ S, c by simp,mean]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum,Finset.sum_div]
  · exact Finset.sum_le_sum h
  · intro i _
    exact (((continuous_deviation j).comp (continuous_apply i)).mul
      hH.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem Bounded.pin_bound (h : Bounded u v J B) (hJ : ∀ e, 0 ≤ J e) (hB : 0 ≤ B)
    (j : Fin N) (hU : Continuous U) (ho : Outside S U) (hf : ∀ i ∈ S, f i = M) :
    |Real.log (partition (potential u v J j f U)) -
      Real.log (partition (pinned u v J S j f U))| ≤
        B * S.card * (Real.exp (2*B) * lock j M) := by
  have hp := continuous_pinned u v J S j f hU
  have ht := continuous_potential u v J j f hU
  let R (σ : I → Spin N) := B * ∑ i ∈ S, deviation j (σ i)
  have hc : Continuous R := continuous_const.mul
    (continuous_finsetSum S fun i _ => (continuous_deviation j).comp (continuous_apply i))
  refine abs_log_partition_sub_le hp ht hc ?_
    (mean_deviation_sum hp j S (fun _ hi => h.pinned_deviation hJ hB j hU ho hf hi) hB)
    (mean_deviation_sum ht j S (fun _ hi => h.local_deviation hJ hB j hU ho hf hi) hB)
  intro σ
  rw [potential,pinned,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  refine (h.exchange_le hJ σ (pin S j σ)).trans_eq ?_
  unfold R
  apply congrArg (B * ·)
  rw [← Finset.sum_subset (s₁ := S) (Finset.subset_univ _)
    (f := fun i => ‖(σ i).val - (pin S j σ i).val‖)
    (fun i _ hi => by simp [pin,hi])]
  exact Finset.sum_congr rfl fun i hi => by simp [pin,hi,targetSpin,deviation]

omit [Fintype I] [DecidableEq I] in
theorem Outside.add (hU : Outside S U) (hV : Outside S V) : Outside S (U+V) :=
  fun σ τ he => congrArg₂ (· + ·) (hU σ τ he) (hV σ τ he)

theorem Cuts.strong (hc : Cuts u v D S) (h : Bounded u v J B) (hJ : ∀ e, 0 ≤ J e)
    (hB : 0 ≤ B) (j : Fin N) (hU : Continuous U) (hV : Continuous V)
    (hi : Inside D U) (ho : Outside D V) (hu : Outside S U) (hv : Outside S V)
    (hf : ∀ i ∈ S, f i = M) :
    |ratio (fun W => Real.log (partition (potential u v J j f W))) U V| ≤
      4 * (B * S.card * (Real.exp (2*B) * lock j M)) := by
  have hz : Outside S (0 : (I → Spin N) → ℝ) := fun _ _ _ => rfl
  have hh := ratio_sub_le (P := fun W => Real.log (partition (potential u v J j f W)))
    (Q := fun W => Real.log (partition (pinned u v J S j f W))) (X := U) (Y := V)
    (h.pin_bound hJ hB j continuous_zero hz hf)
    (h.pin_bound hJ hB j (hU.add hV) (hu.add hv) hf)
    (h.pin_bound hJ hB j hU hu hf) (h.pin_bound hJ hB j hV hv hf)
  rwa [hc.pinned_ratio J j f hU hV hi ho,sub_zero] at hh

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
