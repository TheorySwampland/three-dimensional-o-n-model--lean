module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Cut
import Mathlib.Tactic.Ring

/-! One exterior multiplier, one neighbouring end, and two separated residuals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Wall

open MeasureTheory StatisticalMechanics
open NonGaussian Stress.Fixed

local notation "Ω" => SpinConfiguration 2
local notation "shiftBox" => StatisticalMechanics.move

variable {ν : ProbabilityMeasure Ω} {x y : Site} {s t : ℕ} {F G J U : Observable} {H K D : ℝ}

/-- The multiplier uses only the exterior of the box. -/
def Outside (x : Site) (t : ℕ) (G : Observable) : Prop :=
  DependsOn G ((shiftBox x (box t) : Set Site)ᶜ)

theorem Local.outside (hg : Local y s G) (hd : Disjoint (cube x t) (cube y s)) :
    Outside x t G := by
  refine hg.support.mono ?_
  intro z hz he
  have hx : shiftBox x (box t) ⊆ cube x t :=
    Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega))
  have hy : shiftBox y (box s) ⊆ cube y s :=
    Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega))
  exact Finset.disjoint_left.mp hd (hx he) (hy hz)

theorem exterior (hν : IsFreeBoundaryState betaChi ν) (hf : IsBoundedObservable F)
    (hg : IsBoundedObservable G) (hp : ∀ σ, 0 ≤ G σ) (ho : Outside x t G)
    (hu : IsBoundedObservable U)
    (h : ∀ σ, gibbsAverage (shiftBox x (box (t-1))) F σ ≤ K + U σ) :
    (∫ σ, F σ * G σ ∂ν.toMeasure) ≤ K * (∫ σ, G σ ∂ν.toMeasure) +
      ∫ σ, U σ * G σ ∂ν.toMeasure := by
  have he (σ : Ω) (η : Pattern 2 (shiftBox x (box (t-1)))) :
      G (fillRegion (shiftBox x (box (t-1))) σ η) = G σ := by
    apply ho
    intro z hz
    have hn : z ∉ shiftBox x (box (t-1)) :=
      fun h => hz (Finset.map_subset_map.mpr (Critical.Cut.box_subset (Nat.sub_le t 1)) h)
    exact dite_eq_right hn
  rw [← integral_gibbsAverage_mul (free_isGibbs hν) hf hg he,← integral_const_mul,
    ← integral_add ((hg.integrable ν).const_mul K) ((hu.mul hg).integrable ν)]
  refine integral_mono (((hf.gibbsAverage _).mul hg).integrable ν)
    (((hg.integrable ν).const_mul K).add ((hu.mul hg).integrable ν)) (fun σ => ?_)
  exact (mul_le_mul_of_nonneg_right (h σ) (hp σ)).trans_eq (add_mul _ _ _)

theorem Residual.single (h : Residual ν x t F K D) (hν : IsFreeBoundaryState betaChi ν)
    (hc : Cuts ν H) (ht : 1 ≤ t) (hf : IsBoundedObservable F)
    (hg : IsBoundedObservable G) (hp : ∀ σ, 0 ≤ G σ) (hg' : ∀ σ, G σ ≤ 1)
    (ho : Outside x t G) :
    (∫ σ, F σ * G σ ∂ν.toMeasure) ≤ K * (∫ σ, F σ ∂ν.toMeasure) * (∫ σ, G σ ∂ν.toMeasure) +
      H*D := by
  obtain ⟨U,hu,hD,_,h⟩ := h
  refine (exterior hν hf hg hp ho hu.bounded h).trans (add_le_add le_rfl ?_)
  refine (integral_mono ((hu.bounded.mul hg).integrable ν) (hu.bounded.integrable ν)
    (fun σ => mul_le_of_le_one_right (hu.nonneg σ) (hg' σ))).trans ?_
  exact (hc.single ht hu).trans (mul_le_mul_of_nonneg_left hD (zero_le_one.trans hc.one))

/-- One end of the projected pair suffices to bound the residual term. -/
theorem Residual.near (h : Residual ν x t F K D) (hν : IsFreeBoundaryState betaChi ν)
    (hc : Cuts ν H) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hf : IsBoundedObservable F) (hg : IsBoundedObservable G)
    (hp : ∀ σ, 0 ≤ G σ) (ho : Outside x t G)
    (hj : Local y s J) (hd : Disjoint (cube x t) (cube y s)) (hle : ∀ σ, G σ ≤ J σ) :
    (∫ σ, F σ * G σ ∂ν.toMeasure) ≤ K * (∫ σ, F σ ∂ν.toMeasure) * (∫ σ, G σ ∂ν.toMeasure) +
      H^2 * (D * cost y s J) := by
  obtain ⟨U,hu,hD,_,h⟩ := h
  refine (exterior hν hf hg hp ho hu.bounded h).trans (add_le_add le_rfl ?_)
  refine (integral_mono ((hu.bounded.mul hg).integrable ν) ((hu.bounded.mul hj.bounded).integrable ν)
    (fun σ => mul_le_mul_of_nonneg_left (hle σ) (hu.nonneg σ))).trans ?_
  exact (hc.pair ht hs hd hu hj).1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hD hj.cost_nonneg) (sq_nonneg _))

theorem Residual.far {K' D' : ℝ} (h : Residual ν x t F K D) (h' : Residual ν y s G K' D')
    (hν : IsFreeBoundaryState betaChi ν) (hc : Cuts ν H) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hf : Local x t F) (hg : Local y s G) (hd : Disjoint (cube x t) (cube y s))
    (hK' : 0 ≤ K') :
    (∫ σ, F σ * G σ ∂ν.toMeasure) ≤ (K+K') * (∫ σ, F σ ∂ν.toMeasure) *
      (∫ σ, G σ ∂ν.toMeasure) + H^2 * (D * D') := by
  obtain ⟨U,hu,hD,hmean,h⟩ := h
  obtain ⟨V,hv,hD',_,h'⟩ := h'
  refine (exterior hν hf.bounded hg.bounded hg.nonneg (hg.outside hd) hu.bounded h).trans ?_
  have hh := exterior hν hg.bounded hu.bounded hu.nonneg (hu.outside hd.symm) hv.bounded h'
  simp_rw [mul_comm (G _) (U _),mul_comm (V _) (U _)] at hh
  have hn := mul_nonneg hK' (integral_nonneg (μ := ν.toMeasure) hg.nonneg)
  refine (add_le_add le_rfl (hh.trans (add_le_add (mul_le_mul_of_nonneg_left hmean hn)
    ((hc.pair ht hs hd hu hv).1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hD hD' hv.cost_nonneg (hu.cost_nonneg.trans hD)) (sq_nonneg _)))))).trans_eq ?_
  ring

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
