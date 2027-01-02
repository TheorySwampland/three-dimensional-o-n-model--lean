module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Direction
import Mathlib.Analysis.Analytic.Uniqueness

/-! Multiplication by a fixed power shifts all Taylor coefficients by exactly that number of degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter
open scoped Classical Topology NNReal ENNReal

variable {V B E F G : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {δ : V → B} {f : V → ℝ → E} {g : V → ℝ → F}

variable {x : ℝ → E} {p : FormalMultilinearSeries ℝ ℝ E}

theorem first (hp : HasFPowerSeriesAt x p 0) :
    ∃ q, HasFPowerSeriesAt (fun t : ℝ => t • x t) q 0 ∧
      ∀ k, q.coeff (k+1) = p.coeff k := by
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip
  obtain ⟨r,hr⟩ := hp
  have hh := (L.comp_hasFPowerSeriesOnBall hr).unshift (z := (0:E))
  have he : (fun t => (0:E) + (L ∘ x) t (t-0)) = fun t => t • x t := by
    funext t
    rw [zero_add,sub_zero]
    rfl
  rw [he] at hh
  refine ⟨_,hh.hasFPowerSeriesAt,fun k => ?_⟩
  change (1:ℝ) • p.coeff k = _
  exact one_smul ℝ _

theorem lift (hp : HasFPowerSeriesAt x p 0) (m : ℕ) :
    ∃ q, HasFPowerSeriesAt (fun t : ℝ => t^m • x t) q 0 ∧
      ∀ k, q.coeff (k+m) = p.coeff k := by
  induction m with
  | zero =>
    simp only [pow_zero,one_smul,add_zero]
    exact ⟨p,hp,fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨q,hq,hq'⟩ := ih
    obtain ⟨s,hs,hs'⟩ := first hq
    simp only [smul_smul,← pow_succ'] at hs
    exact ⟨s,hs,fun k => (hs' (k+m)).trans (hq' k)⟩

theorem line_coeff {a : ℝ × B → E} {q : FormalMultilinearSeries ℝ (ℝ × B) E}
    (ha : HasFPowerSeriesAt a q 0) (d : B) (m : ℕ)
    (he : ∀ t : ℝ, a (t,t • d) = t^m • x t)
    (hp : HasFPowerSeriesAt x p 0) (k : ℕ) :
    p.coeff k = q (k+m) (fun _ => (1,d)) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ ((1:ℝ),d)
  have ht : HasFPowerSeriesAt a q (L 0) := by rw [map_zero]; exact ha
  have hu : HasFPowerSeriesAt (a ∘ L) (q.compContinuousLinearMap L) 0 :=
    ht.compContinuousLinearMap
  have ha' : a ∘ L = fun t : ℝ => t^m • x t := by
    funext t
    change a (t * 1,t • d) = _
    rw [mul_one,he]
  rw [ha'] at hu
  obtain ⟨s,hs,hs'⟩ := lift hp m
  rw [← hs',hs.eq_formalMultilinearSeries hu]
  change q (k+m) (fun _ => (1:ℝ) • ((1:ℝ),d)) = _
  rw [one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
