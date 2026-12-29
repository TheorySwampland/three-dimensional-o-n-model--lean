module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Variation.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Jet

/-! # The two derivatives along a spectral path -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Variation

open MeasureTheory Set

variable {q r : ℝ}

open Poisson Filter
open scoped Topology ContDiff

variable {σ : Measure ℝ} {C : ℝ} {g : ℝ → ℝ}

theorem path (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h : σ ≤ ENNReal.ofReal C • weight q) :
    ∃ δ > (0:ℝ),
      (∀ a, |a| < δ → ∀ s, ∀ i j, i+j ≤ 2 →
        ContinuousAt (fun p : ℝ × ℝ => field q h g p.1 p.2 i j) (a,s)) ∧
      ∀ {A S : ℝ → ℝ}, ContDiff ℝ 2 A → ContDiff ℝ 2 S → ∀ t, |A t| < δ →
        let X := field q h g (A t) (S t)
        let F := fun r => cost q h g (A r) (S r)
        HasDerivAt F (low q X (deriv A t) (deriv S t)) t ∧
          HasDerivAt (deriv F) (high q X (deriv A t) (deriv S t)
            (deriv (deriv A) t) (deriv (deriv S) t)) t := by
  obtain ⟨δ,hδ,B,_,hj⟩ := jet_profile hq hg hc
  refine ⟨δ,hδ,?_,?_⟩
  · intro a ha s i j hij
    exact (transfer q h).continuous.continuousAt.comp (hj i j hij a ha s).1
  intro A S hA hS t ht
  let X (r : ℝ) := field q h g (A r) (S r)
  have hv (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) : Differentiable ℝ (deriv f) :=
    (show ContDiff ℝ 1 (deriv f) from ContDiff.deriv' hf).differentiable (by simp)
  refine square_deriv (q := q) (X := X) ?_ (hv A hA t).hasDerivAt (hv S hS t).hasDerivAt
  filter_upwards [hA.continuous.continuousAt.abs.eventually (gt_mem_nhds ht)] with r hr
  intro i j hij
  have he := (hj i j (by omega) _ hr (S r)).2.2 hij
    (A := A) (S := S) rfl rfl (hA.of_le (by simp)) (hS.of_le (by simp))
  have hd := ((transfer q h).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r he
  refine hd.congr_deriv ?_
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  simp only [X,first,field,Nat.add_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Variation
