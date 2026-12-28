module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Sample

/-! Exact exchange of the finite chain sum with Gaussian integration.
This is valid at every hidden configuration. No uniformity in the
number of marks is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open scoped Classical
open Grid (dimension twelfth noise noise_integral)

variable {I : Type} [Fintype I] {ν : Grid.Law}
    {z : Spacing → Spacing} {T : Grid.Table I} {e : Spacing}
    {u : Response.Test} {v : Site} {ρ : ProbabilityMeasure (Data I)} {c B : ℝ}

private theorem integrable_noise (hν : IsFreeBoundaryState betaChi ν)
    (h : MeasurePreserving (spin T z e u v) ν.toMeasure ρ.toMeasure)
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
  refine hr.congr (Eventually.of_forall fun ξ => ?_)
  exact (spin_match hν h).mixed_eq (x+ξ) n i b

private theorem chain_spin (hν : IsFreeBoundaryState betaChi ν)
    (h : MeasurePreserving (spin T z e u v) ν.toMeasure ρ.toMeasure)
    (hc : 0 < c) (hB : 1 ≤ B) (hp : ∀ k, Controlled ρ c B (fun x => x k))
    (M : ℝ) (w : Weight I) (n : ℕ) (σ : SpinConfiguration 2) :
    let F := fun ξ => Response.Root.chain ν M w T (Grid.report T (shiftSpin v σ) ξ) n
    Integrable F (noise I) ∧ (∫ ξ, F ξ ∂noise I) = layer ρ T M w n (spin T z e u v σ) := by
  let f (i : Fin n → I) (b : Fin n → Axis) (ξ : Values I) :=
    w n i b * mixed ν T.signal T.velocity (Grid.report T (shiftSpin v σ) ξ) n i b
  let F (i : Fin n → I) (ξ : Values I) :=
    if Grid.Included T M n i then ∑ b, f i b ξ else 0
  have hi (i b) : Integrable (f i b) (noise I) :=
    (integrable_noise hν h hc hB hp n i b (shiftSpin v σ)).const_mul _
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
    rw [read_spin hν h]
    unfold f meanMixed
    rw [integral_const_mul]
    rfl
  simp only [F,he,ite_false,integral_zero]

theorem root_spin (hν : IsFreeBoundaryState betaChi ν)
    (h : MeasurePreserving (spin T z e u v) ν.toMeasure ρ.toMeasure)
    (hc : 0 < c) (hB : 1 ≤ B) (hp : ∀ k, Controlled ρ c B (fun x => x k))
    (M : ℝ) (w : Weight I) (σ : SpinConfiguration 2) :
    root ρ T M w (spin T z e u v σ) = Response.Root.root ν M w T (shiftSpin v σ) := by
  have h₂ := chain_spin hν h hc hB hp M w 2 σ
  have h₃ := chain_spin hν h hc hB hp M w 3 σ
  rw [root,← h₂.2,← h₃.2,← integral_add h₂.1 h₃.1]
  rfl

theorem discrete_eq (hν : IsFreeBoundaryState betaChi ν)
    (h : MeasurePreserving (spin T z e u v) ν.toMeasure ρ.toMeasure)
    (hc : 0 < c) (hB : 1 ≤ B) (hp : ∀ k, Controlled ρ c B (fun x => x k))
    (M : ℝ) (w : Weight I) :
    pairing ρ T M w = discreteWeight ν z e v M w T u := by
  have hm := measurable_root ρ T M w
  have he : (∫ x, root ρ T M w x ∂ρ.toMeasure) =
      ∫ σ, Response.Root.root ν M w T σ ∂ν.toMeasure := by
    rw [integral_of_preserving (spin_match hν h).preserving hm]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    have hi : shiftSpin v (shiftSpin (-v) σ) = σ := by
      funext y
      simp only [shiftSpin,← add_assoc,neg_add_cancel,zero_add]
    simp only [Function.comp_apply,root_spin hν h hc hB hp,hi]
  refine (integral_of_preserving h (F := fun x =>
    (root ρ T M w x - ∫ y, root ρ T M w y ∂ρ.toMeasure) * outside x)
      ((hm.sub measurable_const).mul measurable_outside)).trans ?_
  simp only [discreteWeight,Grid.centered,he,root_spin hν h hc hB hp,outside_spin]

theorem pairing_layout (ρ : ProbabilityMeasure (Data I)) (D D' : Grid.Table I)
    (hr : D.root = D'.root) (hp : D.pos = D'.pos) (M : ℝ) (w : Weight I) :
    pairing ρ D M w = pairing ρ D' M w := by
  rcases D with ⟨r,p,s,v⟩
  rcases D' with ⟨r',p',s',v'⟩
  dsimp only at hr hp
  subst r' p'
  rfl

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
