module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Root

/-! The root of a report table is a function of the finite vector of its
channels, with the law of this vector as the prior. No translation is made,
so no invariance of the state is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Fixed.Construction.Posterior
open Stress.Shear.Net.Law Stress.Shear.Net.Law.Limit
open Grid (dimension twelfth noise noise_integral)
open scoped Classical

variable {I : Type} {ν : Grid.Law} {z : Spacing → Spacing} {T : Grid.Table I}
    {e : Spacing} {u : Response.Test} {ρ : ProbabilityMeasure (Data I)} {c B : ℝ}

theorem spin_zero (σ : SpinConfiguration 2) :
    spin T z e u 0 σ = channel T.signal T.velocity (Response.Cell.signal z e u.left)
      (Response.Cell.signal z e u.right) σ := by
  have h : QFTInfra.Lattice.MaximalCorrelation.translate (0 : Site) σ = σ := by
    funext x
    exact congrArg σ (zero_add x)
  funext y
  rcases y with ⟨i,_ | b,j⟩ | j
  · exact congrArg (T.signal (i,j)) h
  · exact congrArg (T.velocity i b j) h
  · rfl

theorem channel_match (h : MeasurePreserving (spin T z e u 0) ν.toMeasure ρ.toMeasure) :
    Match ν ρ (spin T z e u 0) T.signal T.velocity signal velocity :=
  ⟨h,fun _ => measurable_pi_apply _,fun _ _ _ => measurable_pi_apply _,
    fun k σ => by rw [spin_zero]; rfl,fun i b j σ => by rw [spin_zero]; rfl⟩

theorem read_channel (h : MeasurePreserving (spin T z e u 0) ν.toMeasure ρ.toMeasure)
    [Fintype I]
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (σ : SpinConfiguration 2) :
    Limit.read ρ id n i b (spin T z e u 0 σ) =
      meanMixed ν T.signal T.velocity n i b (fun k => T.signal k σ) :=
  (channel_match h).mean_eq n i b σ

variable [Fintype I]

private theorem integrable_noise
    (h : MeasurePreserving (spin T z e u 0) ν.toMeasure ρ.toMeasure)
    (hc : 0 < c) (hB : 1 ≤ B) (hp : ∀ k, Controlled ρ c B (fun x => x k))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (σ : SpinConfiguration 2) :
    Integrable (fun ξ => mixed ν T.signal T.velocity (Grid.report T σ ξ) n i b)
      (noise I) := by
  have hs (k : I × Fin 2) : Controlled ρ c B (signal k) := hp (signalIndex k)
  have hv (j d l) : Controlled ρ c B (velocity j d l) := hp (velocityIndex j d l)
  let x : Values I := fun k => T.signal k σ
  let F (ξ : Values I) := mixed ρ signal velocity (x + ξ) n i b
  have hm : Measurable F := (measurable_mixed ρ (fun k => (hs k).measurable)
    (fun j d l => (hv j d l).measurable) n i b).comp (measurable_const.add measurable_id)
  let G (ξ : Values I) := mixedCost c B ^ 2 * (5 * dimension I) ^ 6 *
    (1 + twelfth x + twelfth ξ)
  have hi : Integrable G (noise I) :=
    ((integrable_const (1 + twelfth x)).add (noise_integral I).1).const_mul _
  have hj : Integrable (fun ξ => F ξ ^ 2) (noise I) := hi.mono_nonneg
    (hm.pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)
    (.of_forall (mixed_sq_noise hc hB hs hv n i b x))
  have hr := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hj).integrable
    (by norm_num)
  refine hr.congr (Filter.Eventually.of_forall fun ξ => ?_)
  exact (channel_match h).mixed_eq (x+ξ) n i b

private theorem chain_spin (h : MeasurePreserving (spin T z e u 0) ν.toMeasure ρ.toMeasure)
    (hc : 0 < c) (hB : 1 ≤ B) (hp : ∀ k, Controlled ρ c B (fun x => x k))
    (M : ℝ) (w : Weight I) (n : ℕ) (σ : SpinConfiguration 2) :
    let F := fun ξ => Response.Root.chain ν M w T (Grid.report T σ ξ) n
    Integrable F (noise I) ∧ (∫ ξ, F ξ ∂noise I) = layer ρ T M w n (spin T z e u 0 σ) := by
  let f (i : Fin n → I) (b : Fin n → Axis) (ξ : Values I) :=
    w n i b * mixed ν T.signal T.velocity (Grid.report T σ ξ) n i b
  let F (i : Fin n → I) (ξ : Values I) :=
    if Grid.Included T M n i then ∑ b, f i b ξ else 0
  have hi (i b) : Integrable (f i b) (noise I) :=
    (integrable_noise h hc hB hp n i b σ).const_mul _
  have hj (i) : Integrable (F i) (noise I) := by
    by_cases he : Grid.Included T M n i
    · simp only [F,he,ite_true]
      exact integrable_finsetSum _ fun _ _ => hi _ _
    simp only [F,he,ite_false]
    exact integrable_const _
  refine ⟨(integrable_finsetSum Finset.univ (fun i _ => hj i)).const_mul _,?_⟩
  change (∫ ξ, (n.factorial:ℝ)⁻¹ * ∑ i, F i ξ ∂noise I) = _
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hj i),layer]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases he : Grid.Included T M n i
  · simp only [F,he,ite_true]
    rw [integral_finsetSum _ (fun b _ => hi i b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [read_channel h]
    unfold f meanMixed
    rw [integral_const_mul]
    rfl
  simp only [F,he,ite_false,integral_zero]

theorem root_channel (h : MeasurePreserving (spin T z e u 0) ν.toMeasure ρ.toMeasure)
    (hc : 0 < c) (hB : 1 ≤ B) (hp : ∀ k, Controlled ρ c B (fun x => x k))
    (M : ℝ) (w : Weight I) (σ : SpinConfiguration 2) :
    Limit.root ρ T M w (spin T z e u 0 σ) = Response.Root.root ν M w T σ := by
  have h₂ := chain_spin h hc hB hp M w 2 σ
  have h₃ := chain_spin h hc hB hp M w 3 σ
  rw [Limit.root,← h₂.2,← h₃.2,← integral_add h₂.1 h₃.1]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
