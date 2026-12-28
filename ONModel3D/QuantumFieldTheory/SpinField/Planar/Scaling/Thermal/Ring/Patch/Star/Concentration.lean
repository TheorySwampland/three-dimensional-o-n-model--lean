module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Star.Graph
import ONModel3D.StatisticalMechanics.FixedCenter.Concentration

/-! Pin two separate finite stars by averaging over their common
rotations. The averaged observable takes the same value on all
maximizers of the two-star interaction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Lattice.Certificate (score continuous_score)
open scoped Topology

variable {V : Type} {A B : Finset V} {a b : V}

private theorem maximal (A : Finset V) (a : V) (z : V → Circle) :
    score A a z ≤ score A a 1 ∧
      (score A a z = score A a 1 → ∀ x ∈ A, z x = z a) := by
  have h (x : V) (_ : x ∈ A) :
      XY.re (z x / z a) ≤ XY.re ((1 : V → Circle) x / (1 : V → Circle) a) := by
    simp only [Pi.one_apply, div_one, XY.re, Circle.coe_one, Complex.one_re]
    exact (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  refine ⟨Finset.sum_le_sum h, fun he x hx => ?_⟩
  have hr := (Finset.sum_eq_sum_iff_of_le h).mp he x hx
  simp only [Pi.one_apply, div_one, XY.re, Circle.coe_one, Complex.one_re] at hr
  apply div_eq_one.mp
  apply Circle.ext
  rw [Circle.coe_one]
  refine Complex.ext hr ?_
  rw [Complex.one_im]
  exact Complex.abs_re_eq_norm.mp (by rw [Circle.norm_coe, hr, abs_one])

variable [DecidableEq V]

private theorem factors (z : V → Circle)
    (he : score A a z + score B b z = score A a 1 + score B b 1) :
    ∃ u : Option (Option V) → Circle, z = u ∘ root A B := by
  obtain ⟨hA, ha⟩ := maximal A a z
  obtain ⟨hB, hb⟩ := maximal B b z
  have ha' := ha (by linarith only [he, hA, hB])
  have hb' := hb (by linarith only [he, hA, hB])
  refine ⟨fun x => x.elim (z a) (fun y => y.elim (z b) z), ?_⟩
  funext x
  by_cases hx : x ∈ A
  · rw [Function.comp_apply, root, ite_eq_left hx]
    exact ha' x hx
  by_cases hy : x ∈ B
  · rw [Function.comp_apply, root, ite_eq_right hx, ite_eq_left hy]
    exact hb' x hy
  rw [Function.comp_apply, root, ite_eq_right hx, ite_eq_right hy]
  rfl

private theorem unchanged (ha : a ∈ A) (hb : b ∈ B) (hd : Disjoint A B)
    (z : V → Circle) (θ : Option (Option V) → Circle) :
    score A a ((θ ∘ root A B) * z) + score B b ((θ ∘ root A B) * z) =
      score A a z + score B b z := by
  have h (D : Finset V) (d : V) (hD : ∀ x ∈ D, root A B x = root A B d) :
      score D d ((θ ∘ root A B) * z) = score D d z := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Pi.mul_apply, Function.comp_apply, hD x hx, mul_div_mul_left_eq_div]
  have hd' (x : V) (hx : x ∈ B) : x ∉ A := fun h => Finset.disjoint_left.mp hd h hx
  exact congrArg₂ (· + ·) (h A a (fun x hx => by simp [root, hx, ha]))
    (h B b (fun x hx => by simp [root, hx, hb, hd' x hx, hd' b hb]))

variable [Fintype V]

omit [Fintype V] in
private theorem rotate (A B : Finset V) {F : (V → Circle) → ℝ} (hF : Continuous F) :
    Continuous (Function.uncurry fun z (θ : Option (Option V) → Circle) =>
      F ((θ ∘ root A B) * z)) := by
  have hc : Continuous (fun p : (V → Circle) × (Option (Option V) → Circle) =>
      (p.2 ∘ root A B) * p.1) :=
    continuous_pi fun x => ((continuous_apply (root A B x)).comp continuous_snd).mul
      ((continuous_apply x).comp continuous_fst)
  exact hF.comp hc

private theorem average {F W : (V → Circle) → ℝ} (hF : Continuous F) (hW : Continuous W)
    (hi : ∀ z (θ : Option (Option V) → Circle), W ((θ ∘ root A B) * z) = W z) :
    (∫ z, W z * (∫ θ, F ((θ ∘ root A B) * z) ∂XY.product (Option (Option V))) ∂XY.product V) =
      ∫ z, W z * F z ∂XY.product V := by
  have he := integral_integral_swap (μ := XY.product V) (ν := XY.product (Option (Option V)))
    ((rotate A B (hW.fun_mul hF)).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hshift (θ : Option (Option V) → Circle) := integral_mul_left_eq_self
    (μ := XY.product V) (fun z => W z * F z) (θ ∘ root A B)
  simp_rw [hshift] at he
  simpa only [hi, integral_const_mul, integral_const, probReal_univ, one_smul] using he

/-- Joint concentration at the two stars. Every maximizing configuration
comes from one assignment of angles to the separately wired vertices. -/
theorem star_integral (A B : Finset V) (a b : V) (ha : a ∈ A) (hb : b ∈ B)
    (hd : Disjoint A B) {F : (V → Circle) → ℝ} (hF : Continuous F) :
    Tendsto (fun t : ℝ => ∫ z, F z ∂(XY.product V).tilted
      (fun z => t * (score A a z + score B b z))) atTop
      (𝓝 (∫ θ, F (θ ∘ root A B) ∂XY.product (Option (Option V)))) := by
  let U (z : V → Circle) := score A a z + score B b z
  let H (z : V → Circle) :=
    ∫ θ, F ((θ ∘ root A B) * z) ∂XY.product (Option (Option V))
  have hu : Continuous U := (continuous_score A a).add (continuous_score B b)
  have hh : Continuous H := continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun z (θ : Option (Option V) → Circle) => F ((θ ∘ root A B) * z))
    isCompact_univ (rotate A B hF).continuousOn (fun _ z _ hz => (hz (Set.mem_univ z)).elim))

  have hm (z) : U z ≤ U 1 := add_le_add (maximal A a z).1 (maximal B b z).1
  have hv (z) (hz : U z = U 1) :
      H z = ∫ θ, F (θ ∘ root A B) ∂XY.product (Option (Option V)) := by
    obtain ⟨u, rfl⟩ := factors z hz
    exact integral_mul_right_eq_self (fun θ => F (θ ∘ root A B)) u
  refine (FixedCenter.tendsto_tilted_of_max (XY.product V) hu hh hm hv).congr' ?_
  filter_upwards with t
  rw [integral_tilted, integral_tilted]
  simp only [smul_eq_mul]
  refine average (A := A) (B := B) hF ((hu.const_mul t).rexp.div_const _) ?_
  intro z θ
  simp only [U, unchanged ha hb hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch
