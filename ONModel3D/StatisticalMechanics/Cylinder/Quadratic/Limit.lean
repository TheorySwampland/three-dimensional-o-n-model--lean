module

public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Tilt
public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Probe
import ONModel3D.StatisticalMechanics.Cylinder.Selected.Injective
import ONModel3D.StatisticalMechanics.Stiffness.Window.Limit
import Mathlib.Tactic

/-! A block tilt and the homogeneous field may both tend to zero while
the block grows. Every limit of the block averages is stationary and Gibbs,
so any upper bound on stationary Gibbs states controls the tilted test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic

open Filter MeasureTheory PhaseDiagram Stiffness.Window
open Typical (cube)
open scoped Topology

variable {N : ℕ+} {β u ε : ℝ} {n : ℕ} {F : C(Spin N, ℝ)}

def state {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (hn : 1 ≤ n)
    (β : ℝ) (F : C(Spin N, ℝ)) (p : Site →+ T) (h t : ℝ) :
    ProbabilityMeasure (SpinConfiguration N) :=
  cubeLaw hn (periodLaw p (loadLaw β p (energy F ((cube n).image p) h t)))

theorem state_bound (hf : Below β F u) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ hn : 1 ≤ n, ∀ a b d : ℕ+,
      n ≤ a.val → n ≤ b.val → n ≤ d.val → ∀ h : ℝ, 0 ≤ h → h ≤ t →
      (∫ σ, F (σ 0) ∂(state hn β F (High.box a b d) h t).toMeasure) < u + ε := by
  by_contra! hc
  let t (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
  have ht (i : ℕ) : 0 < t i := by unfold t; positivity
  choose n hn h₁ a b d ha hb hd h hh h' hbad using fun i : ℕ => hc (t i) (ht i) i
  have ht₀ : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh₀ := squeeze_zero hh h' ht₀
  have hn₀ : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  let p := fun i => High.box (a i) (b i) (d i)
  have hp (S : Finset Site) : ∀ᶠ i in atTop, Set.InjOn (p i) (S : Set Site) :=
    Selected.eventual_inj (tendsto_atTop_mono ha hn₀)
      (tendsto_atTop_mono hb hn₀) (tendsto_atTop_mono hd hn₀) S
  let v := fun i => state (h₁ i) β F (p i) (h i) (t i)
  obtain ⟨ν, φ, hφ, hv⟩ := CompactSpace.tendsto_subseq v
  have hs : IsTranslationInvariant ν :=
    stationary (u := fun i => periodLaw (p (φ i)) (loadLaw β (p (φ i))
      (energy F ((cube (n (φ i))).image (p (φ i))) (h (φ i)) (t (φ i)))))
      (fun i => h₁ (φ i)) (hn₀.comp hφ.tendsto_atTop) hv
  have hg : IsGibbsState β ν := by
    refine gibbs_of_defect hv fun Λ S G => ?_
    change Tendsto ((fun i => ∫ σ, defect β Λ G σ ∂(v i).toMeasure) ∘ φ) atTop (𝓝 0)
    refine Tendsto.comp ?_ hφ.tendsto_atTop
    have hz := ((((hh₀.mul_const (Λ.card * ‖spinCoordinate N 0‖)).add
      (ht₀.mul_const (Λ.card * ‖F‖))).rexp.sub_const 1).const_mul (2 * ‖observe G‖))
    simp only [zero_mul, zero_add, Real.exp_zero, sub_self, mul_zero] at hz
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hp (neighborhood Λ ∪ S)] with i hi
    exact defect_cube hi G F ((cube (n i)).image (p i)) (hh i) (ht i).le (h₁ i)
  let H : C(SpinConfiguration N, ℝ) := ⟨fun σ => F (σ 0), F.continuous.comp (continuous_apply 0)⟩
  have hu : u + ε ≤ ∫ σ, H σ ∂ν.toMeasure :=
    ge_of_tendsto (((ProbabilityMeasure.continuous_integral_continuousMap H).tendsto _).comp hv)
      (.of_forall fun i => hbad (φ i))
  exact (lt_add_of_pos_right u he).not_ge (hu.trans (hf ν hs hg))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic
end
