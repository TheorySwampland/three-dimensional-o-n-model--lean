module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Insert

/-! The lattice Laplacian of a covariance with a one-site observable,
reconnect/prefix.md (5). Across the middle plane it costs the near price of the
other observable and the twice inserted autocovariance of the site observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory ProbabilityTheory QFTInfra QFTInfra.LatticeMaximalCorrelation
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction (midpoint_sq)
open Infrared (step)
open Radial (rad lap)

local notation "τ" => LatticeMaximalCorrelation.shift

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F G H : Configuration S → ℝ} {r : ℕ}

/-- The Laplacian of the translates of an observable. -/
def spread (G : Configuration S → ℝ) (x : Site) : Configuration S → ℝ :=
  ∑ k : Fin 3, ((τ x G - τ (x + step k) G) + (τ x G - τ (x - step k) G))

theorem spread_right (hμ : IsReflectionPositiveState μ) [IsProbabilityMeasure μ]
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (x : Site) :
    covariance F (spread G x) μ = lap (lag μ F G) x := by
  have hs (y : Site) := mem_shift hμ y hG
  rw [spread,covariance_sum_right (fun k => ((hs _).sub (hs _)).add ((hs _).sub (hs _))) hF,lap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [covariance_add_right hF ((hs _).sub (hs _)) ((hs _).sub (hs _)),
    covariance_sub_right hF (hs _) (hs _),covariance_sub_right hF (hs _) (hs _)]
  rfl

theorem spread_mem (hμ : IsReflectionPositiveState μ) (hG : MemLp G 2 μ) (x : Site) :
    MemLp (spread G x) 2 μ :=
  memLp_finsetSum' _ fun _ _ => ((mem_shift hμ _ hG).sub (mem_shift hμ _ hG)).add
    ((mem_shift hμ _ hG).sub (mem_shift hμ _ hG))

theorem lap_reverse (κ : Site → ℝ) (z x : Site) :
    lap (fun y => κ (z - y)) x = lap κ (z - x) := by
  simp only [lap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show z - (x + step k) = z - x - step k by abel,show z - (x - step k) = z - x + step k by abel]
  ring

/-- Two inserted observables read the twice inserted covariance. -/
theorem spread_spread (hμ : IsReflectionPositiveState μ) [IsProbabilityMeasure μ]
    (hG : MemLp G 2 μ) (x y : Site) :
    covariance (spread G x) (spread G y) μ = lap (lap (lag μ G G)) (y - x) := by
  have h1 : lag μ (spread G x) G = fun z => lap (lag μ G G) (z - x) := by
    funext z
    rw [lag,covariance_comm]
    have h2 := spread_right hμ (mem_shift hμ z hG) hG x
    rw [h2]
    have h3 : lag μ (τ z G) G = fun y => lag μ G G (z - y) := by
      funext y
      rw [lag,covariance_comm]
      exact lag_shift hμ hG hG y z
    rw [h3,lap_reverse]
  rw [spread_right hμ (spread_mem hμ hG x) hG y,h1]
  simp only [lap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show y + step k - x = y - x + step k by abel,show y - step k - x = y - x - step k by abel]

omit [MeasurableSpace S] in
/-- A one-site observable is reflected with its site. -/
theorem spread_reflect (hG : ∀ σ ω : Configuration S, σ 0 = ω 0 → G σ = G ω) (i : Fin 3) (u : ℤ)
    (x : Site) : (Normal.axis i).reflect u (spread G x) = spread G ((Normal.axis i).mirror u x) := by
  have h1 (y : Site) : (fun σ : Configuration S => τ y G (σ ∘ (Normal.axis i).mirror u)) =
      τ ((Normal.axis i).mirror u y) G := by
    funext σ
    refine hG _ _ ?_
    change σ ((Normal.axis i).mirror u (y + 0)) = σ ((Normal.axis i).mirror u y + 0)
    rw [add_zero,add_zero]
  have h2 (y : Site) (k : Fin 3) (s : ℤ) : (Normal.axis i).mirror u (y + s • step k) =
      (Normal.axis i).mirror u y + (if k = i then -s else s) • step k := by
    rw [Normal.axis_mirror]
    funext l
    by_cases hl : l = i
    · subst hl
      by_cases hk : k = l
      · subst hk; simp [axisReflection,step]; ring
      · simp [axisReflection,step,hk,Ne.symm hk]
    · by_cases hk : k = i
      · subst hk; simp [axisReflection,step,hl]
      · simp [axisReflection,step,hl,hk]
  funext σ
  have h3 (y : Site) : τ y G (σ ∘ (Normal.axis i).mirror u) =
      τ ((Normal.axis i).mirror u y) G σ := congrFun (h1 y) σ
  change (∑ k : Fin 3, ((τ x G - τ (x + step k) G) + (τ x G - τ (x - step k) G)))
    (σ ∘ (Normal.axis i).mirror u) = _
  simp only [spread,Finset.sum_apply,Pi.add_apply,Pi.sub_apply,h3]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h4 := h2 x k 1
  have h5 := h2 x k (-1)
  rw [one_smul] at h4
  rw [neg_one_smul,← sub_eq_add_neg] at h5
  rw [h4,h5]
  by_cases hk : k = i
  · simp only [hk,ite_true,neg_neg,neg_one_smul,one_smul,← sub_eq_add_neg]
    ring
  · simp only [hk,ite_false,neg_one_smul,one_smul,← sub_eq_add_neg]

theorem spread_local (hμ : IsReflectionPositiveState μ)
    (hG : IsLocalL2 μ (Metric.closedBall 0 (0:ℕ)) G) (hr : 1 ≤ r) (x : Site) :
    IsLocalL2 μ (Metric.closedBall x r) (spread G x) := by
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h1 (y : Site) (hy : dist y x ≤ 1) : IsLocalL2 μ (Metric.closedBall x r) (τ y G) := by
    refine (hG.pullback (hμ.stationary y)).mono ?_
    rintro _ ⟨z,hz,rfl⟩
    have hz0 : z = 0 := by simpa using hz
    rw [hz0,add_zero]
    exact hy.trans hr1
  have hs (k : Fin 3) : ‖step k‖ ≤ 1 := by
    rw [step,Pi.norm_single]
    simp
  refine IsLocalL2.sum fun k _ => ((h1 x (by simp)).sub (h1 _ ?_)).add ((h1 x (by simp)).sub (h1 _ ?_))
  · rw [dist_eq_norm,add_sub_cancel_left]; exact hs k
  · rw [dist_eq_norm,sub_sub_cancel_left,norm_neg]; exact hs k

/-- The Laplacian of the covariance across the middle plane. The last clause is the
positivity that allows a sum over several site observables. -/
theorem lap_lag (hμ : IsReflectionPositiveState μ) [IsProbabilityMeasure μ]
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (hG : IsLocalL2 μ (Metric.closedBall 0 (0:ℕ)) G)
    (hG0 : ∀ σ ω : Configuration S, σ 0 = ω 0 → G σ = G ω) (hr : 1 ≤ r) {x : Site} {i : Fin 3}
    (hx : 2*r ≤ (x i).natAbs) :
    lap (lag μ F G) x ^ 2 ≤ (Normal.axis i).reflectedCov μ (x i) F *
      lap (lap (lag μ G G)) (Pi.single i (-x i)) := by
  have h1 := midpoint_sq hμ hF (spread_local hμ hG hr x) i (by
    simp only [Pi.zero_apply,zero_sub,abs_neg,Int.abs_eq_natAbs]
    exact_mod_cast hx)
  rw [spread_right hμ hF.memLp hG.memLp] at h1
  simp only [Pi.zero_apply,zero_add] at h1
  refine h1.trans_eq ?_
  congr 1
  rw [Normal.reflectedCov,spread_reflect hG0,spread_spread hμ hG.memLp]
  congr 1
  rw [Normal.axis_mirror]
  funext l
  by_cases hl : l = i
  · subst hl; simp [axisReflection]
  · simp [axisReflection,hl]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
