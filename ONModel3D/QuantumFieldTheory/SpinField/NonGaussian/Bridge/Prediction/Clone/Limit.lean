module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Bound

/-! For any convergent table of remaining fractions the radial
moments converge to those of independent circles. The derivatives
converge with exactly the same dominating series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Filter NormedSpace
open scoped Topology ComplexConjugate
variable {I : Type} [DecidableEq I] [Fintype I]

def circle (r : I → ℝ) : Terms I := fun p q =>
  if p = q then ((∏ i, r i ^ q i : ℝ) : ℂ) else 0

variable {α : Type} {l : Filter α} {J : I → I → ℝ} {J' : α → I → I → ℝ}
    {h : I → ℂ} {h' : α → I → ℂ} {f : Terms I} {f' : α → Terms I}
    {M : α → ℕ} {n : α → I → ℕ} {r : I → ℝ}

omit [DecidableEq I] in
theorem seed_limit (hm : Tendsto M l atTop)
    (hn : ∀ i, Tendsto (fun u => (n u i:ℝ) / M u) l (𝓝 (r i))) (p q : I → ℕ) :
    Tendsto (fun u => seed (M u) (n u) p q) l (𝓝 (circle r p q)) := by
  by_cases he : p = q
  · simp only [seed,circle,he,ite_true]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (falling_limit hm hn q)
  simp [circle,seed,he]
  exact tendsto_const_nhds

theorem series_limit (hj : Tendsto J' l (𝓝 J)) (hh : Tendsto h' l (𝓝 h))
    (hf : ∀ p q, Tendsto (fun u => f' u p q) l (𝓝 (f p q))) (p q : I → ℕ) (k : ℕ) :
    Tendsto (fun u => series (J' u) (h' u) (f' u) k p q) l (𝓝 (series J h f k p q)) := by
  induction k generalizing p q with
  | zero => exact hf p q
  | succ k ih =>
    simp only [series,move]
    refine ((tendsto_finsetSum _ (fun i _ =>
      (continuous_star.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hh i)).mul
        (ih _ _))).add (tendsto_finsetSum _ (fun i _ =>
      (tendsto_pi_nhds.mp hh i).mul (ih _ _)))).add ?_
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hj i) j)).mul (ih _ _)

theorem sum_limit (hj : Tendsto J' l (𝓝 J)) (hh : Tendsto h' l (𝓝 h))
    (hf : ∀ p q, Tendsto (fun u => f' u p q) l (𝓝 (f p q)))
    (hu : ∀ᶠ u in l, ∀ p q, ‖f' u p q‖ ≤ 1) (p q : I → ℕ) :
    Tendsto (fun u => sum (J' u) (h' u) (f' u) p q) l (𝓝 (sum J h f p q)) := by
  let K := actionSize J h + 1
  have hb : ∀ᶠ u in l, actionSize (J' u) (h' u) ≤ K :=
    (size_continuous.continuousAt.tendsto.comp (hj.prodMk_nhds hh)).eventually
      (ge_mem_nhds (show actionSize J h < K by unfold K; linarith))
  refine tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial K)
    (fun k => (series_limit hj hh hf p q k).const_mul _) ?_
  filter_upwards [hb,hu] with u hb' hu'
  exact term_norm hu' hb' p q

theorem clone_limit (hj : Tendsto J' l (𝓝 J)) (hh : Tendsto h' l (𝓝 h))
    (hm : Tendsto M l atTop) (hn : ∀ᶠ u in l, ∀ i, n u i ≤ M u)
    (hr : ∀ i, Tendsto (fun u => (n u i:ℝ) / M u) l (𝓝 (r i))) (p q : I → ℕ) :
    Tendsto (fun u => sum (J' u) (h' u) (seed (M u) (n u)) p q) l
      (𝓝 (sum J h (circle r) p q)) := by
  refine sum_limit hj hh (seed_limit hm hr) ?_ p q
  filter_upwards [hn,hm.eventually (eventually_gt_atTop 0)] with u hu hm'
  exact seed_bound hm' hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end
