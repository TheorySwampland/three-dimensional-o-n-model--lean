module

public import ONModel3D.StatisticalMechanics.LeeYang.Pair
public import ONModel3D.StatisticalMechanics.LeeYang.Cone
public import ONModel3D.StatisticalMechanics.LeeYang.Beam

/-! Transfer the real Rayleigh inequality to limits of the evaluations
and their directional derivatives, continuity/last-axis.md, lines 22–34. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter MvPolynomial
open scoped Topology

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N} {x u v : Axis I N → ℝ}

theorem limit_pair {d : ℕ → ℕ} {P : ℕ → MvPolynomial (Axis I N) ℝ} {p h k c : ℂ}
    (hh : ∀ᶠ m in atTop, (P m).IsHomogeneous (d m) ∧
      ∀ e ∈ future I a, (P m).HyperbolicAt e)
    (hu : u ∈ causal I a) (hv : v ∈ causal I a) (hp : p ≠ 0)
    (h0 : Tendsto (fun m => (eval x (P m) : ℂ)) atTop (𝓝 p))
    (h1 : Tendsto (fun m => (eval x (dir u (P m)) : ℂ)) atTop (𝓝 h))
    (h2 : Tendsto (fun m => (eval x (dir v (P m)) : ℂ)) atTop (𝓝 k))
    (h3 : Tendsto (fun m => (eval x (dir v (dir u (P m))) : ℂ)) atTop (𝓝 c)) :
    (c * p).re ≤ (h * k).re := by
  have he := future_beam (I := I) (f := fun _ => 1) a (fun _ => zero_lt_one)
  refine le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto _).comp (h3.mul h0))
    ((Complex.continuous_re.tendsto _).comp (h1.mul h2)) ?_
  filter_upwards [hh, h0.eventually_ne hp] with m hm hn
  simp only [Function.comp_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine rayleigh_limit (e := beam (fun _ => 1) a) hm.1 ?_ (Complex.ofReal_ne_zero.mp hn)
  intro δ hδ r t hr ht
  have hδe := future_smul he hδ
  exact hm.2 _ (future_add (future_smul (causal_add_future hu hδe) hr)
    (future_smul (causal_add_future hv hδe) ht))

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
