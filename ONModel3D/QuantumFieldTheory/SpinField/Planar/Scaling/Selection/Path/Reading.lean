module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Displacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Visit

/-! At two consecutive detector readings we need only second-order
accuracy, at some sufficiently large truncation. The two readings may
have different order thresholds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Asymptotics Filter Finset Meet Reference
open scoped Topology

variable {ι X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {w w' : ι → ℝ} {y : ι → X} {P : V →L[ℝ] E}
    {f : ι → FormalMultilinearSeries ℝ X X}
    {q : ι → FormalMultilinearSeries ℝ X V}

/-- It suffices to approximate a reading at one fixed sufficiently high order. -/
theorem lower_first {z : ι → V} {m : ℕ} (hq : BoundedCoeff l q) (hm : 1 ≤ m)
    (hs : Small l y w) (hy : y =O[l] w)
    (he : (fun s => jet q m y s - z s) =O[l] fun s => w s ^ 2) :
    (fun s => jet q 1 y s - z s) =O[l] fun s => w s ^ 2 := by
  have hb := (hq.tail hs.displacement hm).trans (hy.norm_left.pow 2)
  exact (he.sub hb).congr_left fun _ => sub_sub_sub_cancel_left _ _ _

theorem projected_lower {m : ℕ} {z : ι → V}
    (hq : BoundedCoeff l (fun i => P.compFormalMultilinearSeries (q i))) (hm : 1 ≤ m)
    (hs : Small l y w) (hy : y =O[l] w)
    (he : (fun s => P (jet q m y s - z s)) =O[l] fun s => w s ^ 2) :
    (fun s => P (jet q 1 y s - z s)) =O[l] fun s => w s ^ 2 := by
  have hi (n : ℕ) : (fun s => P (jet q n y s - z s)) =
      (fun s => jet (fun j => P.compFormalMultilinearSeries (q j)) n y s - P (z s)) := by
    funext i
    simp only [jet, FormalMultilinearSeries.partialSum, map_sub, map_sum,
      ContinuousLinearMap.compFormalMultilinearSeries_apply']
  rw [hi] at he ⊢
  exact lower_first hq hm hs hy he

/-- Adjacent readings of an arbitrary actual law. No equality of the two
laws or of their detector values is needed. -/
theorem drift_of_readings {x₀ x₁ : ι → X} {q₀ q₁ : ι → FormalMultilinearSeries ℝ X X}
    (h₀ : Readout l y w x₀ q₀) (h₁ : Readout l y w x₁ q₁)
    (he : ∀ᶠ s in l, f s = q₁ s - q₀ s)
    (hf : BoundedCoeff l f) (hs : Small l y w) (hy : y =O[l] w) :
    (fun s => jet f 1 y s - (x₁ s - x₀ s)) =O[l] fun s => w s ^ 2 := by
  obtain ⟨m, hm, hm₀, hm₁⟩ := ((eventually_ge_atTop 1).and ((h₀ 2).and (h₁ 2))).exists
  refine lower_first hf hm hs hy ((hm₁.sub hm₀).congr' ?_ EventuallyEq.rfl)
  filter_upwards [he] with s h
  simp only [jet_eq_sum, term, h, FormalMultilinearSeries.sub_apply, _root_.sub_apply,
    sum_sub_distrib]
  abel

theorem drift_of_words {α : Type*} [Fintype α] (D : Detector α X)
    {t₀ t₁ : ι → Table α} {u₀ u₁ : Expansion ι α X}
    (h₀ : Accurate l y w t₀ u₀ D.sites) (h₁ : Accurate l y w t₁ u₁ D.sites)
    (he : ∀ᶠ s in l, f s = D.series u₁ s - D.series u₀ s)
    (hf : BoundedCoeff l f) (hs : Small l y w) (hy : y =O[l] w) :
    (fun s => jet f 1 y s - (D.eval (t₁ s) - D.eval (t₀ s))) =O[l] fun s => w s ^ 2 :=
  drift_of_readings (D.readout h₀ (Eventually.of_forall fun _ => rfl))
    (D.readout h₁ (Eventually.of_forall fun _ => rfl)) he hf hs hy

/-- Origin variation of the projected correction from any common
differentiable local formula, allowing errors of order speed. -/
theorem variation_of_formula {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x z : ι → F} {x₀ : F} {K : F → X →L[ℝ] E} {D : F →L[ℝ] X →L[ℝ] E}
    {a b : ι → X →L[ℝ] E} (h : HasStrictFDerivAt K D x₀)
    (hx : Tendsto x l (𝓝 x₀)) (hz : Tendsto z l (𝓝 x₀))
    (hstep : (fun s => x s - z s) =O[l] w)
    (ha : (fun s => a s - K (x s)) =O[l] w) (hb : (fun s => b s - K (z s)) =O[l] w) :
    (fun s => a s - b s) =O[l] w := by
  have hk := (h.isBigO_sub.comp_tendsto (hx.prodMk_nhds hz)).trans hstep
  refine ((ha.add hk).sub hb).congr_left fun s => ?_
  simp only [Function.comp_apply, sub_add_sub_cancel, sub_sub_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
