module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Plane
public import ONModel3D.StatisticalMechanics.GibbsLimit
import Mathlib.MeasureTheory.Integral.Prod

/-! The conditional mean given finitely many spins is a ratio of two readings of
the update kernel of these spins. When the law and a parameter of the kernel
converge together, the pairing of two conditional means converges as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory CenterPlane
open scoped Topology

variable {N : ℕ+} {S : Finset Site} {μ : ProbabilityMeasure (SpinConfiguration N)}

/-- Drawing the spins of `S` again from the density `κ` preserves the law. -/
def Resampled (κ : C(SpinConfiguration N × Pattern N S,ℝ))
    (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ H : C(SpinConfiguration N,ℝ), (∫ σ, H σ ∂μ.toMeasure) =
    ∫ σ, ∫ v, H (fillRegion S σ v) * κ (σ,v) ∂reference N S ∂μ.toMeasure

/-- The reading of `F` with the pattern `v` on `S`. -/
def pinned (κ : C(SpinConfiguration N × Pattern N S,ℝ)) (F : C(SpinConfiguration N,ℝ))
    (μ : ProbabilityMeasure (SpinConfiguration N)) (v : Pattern N S) : ℝ :=
  ∫ σ, F (fillRegion S σ v) * κ (σ,v) ∂μ.toMeasure

def posterior (κ : C(SpinConfiguration N × Pattern N S,ℝ)) (F : C(SpinConfiguration N,ℝ))
    (μ : ProbabilityMeasure (SpinConfiguration N)) (σ : SpinConfiguration N) : ℝ :=
  pinned κ F μ (fun i => σ i.val) / pinned κ 1 μ fun i => σ i.val

theorem pinned_pos {κ : C(SpinConfiguration N × Pattern N S,ℝ)} (hκ : ∀ p, 0 < κ p)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (v : Pattern N S) : 0 < pinned κ 1 μ v := by
  have hc : Continuous fun σ => κ (σ,v) := κ.continuous.comp (continuous_id.prodMk continuous_const)
  simp only [pinned,ContinuousMap.one_apply,one_mul]
  refine (integral_pos_iff_support_of_nonneg (fun σ => (hκ (σ,v)).le)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).mpr ?_
  rw [Function.support_eq_univ fun σ => (hκ (σ,v)).ne',measure_univ]
  exact zero_lt_one

section Joint

variable {X : Type*} [TopologicalSpace X] (κ : C(X × SpinConfiguration N × Pattern N S,ℝ))

def slice (x : X) : C(SpinConfiguration N × Pattern N S,ℝ) := κ.comp ⟨(x,·),by fun_prop⟩

theorem continuous_pinned (F : C(SpinConfiguration N,ℝ)) :
    Continuous fun p : (X × ProbabilityMeasure (SpinConfiguration N)) × Pattern N S =>
      pinned (slice κ p.1.1) F p.1.2 p.2 := by
  let G : C((X × Pattern N S) × SpinConfiguration N,ℝ) :=
    ⟨fun p => F (fillRegion S p.2 p.1.2) * κ (p.1.1,p.2,p.1.2),
      (F.continuous.comp ((continuous_fillRegion S).comp (continuous_snd.prodMk
        (continuous_snd.comp continuous_fst)))).mul (κ.continuous.comp
          ((continuous_fst.comp continuous_fst).prodMk
            (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))⟩
  exact continuous_iff_continuousAt.mpr fun p => tendsto_integral_joint
    (((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto p)
    ((continuous_snd.comp continuous_fst).tendsto p) G

theorem continuous_posterior (hκ : ∀ p, 0 < κ p) (F : C(SpinConfiguration N,ℝ)) :
    Continuous fun p : (X × ProbabilityMeasure (SpinConfiguration N)) × SpinConfiguration N =>
      posterior (slice κ p.1.1) F p.1.2 p.2 := by
  have hv : Continuous fun p : (X × ProbabilityMeasure (SpinConfiguration N)) ×
      SpinConfiguration N => (p.1,fun i : ↥S => p.2 i.val) :=
    continuous_fst.prodMk (continuous_pi fun i => (continuous_apply _).comp continuous_snd)
  exact ((continuous_pinned κ F).comp hv).div ((continuous_pinned κ 1).comp hv)
    fun p => (pinned_pos (fun q => hκ (p.1.1,q)) _ _).ne'

end Joint

private theorem integral_pinned {κ : C(SpinConfiguration N × Pattern N S,ℝ)}
    (h : Resampled κ μ) (F : C(SpinConfiguration N,ℝ)) :
    (∫ σ, F σ ∂μ.toMeasure) = ∫ v, pinned κ F μ v ∂reference N S := by
  let f (σ : SpinConfiguration N) (v : Pattern N S) := F (fillRegion S σ v) * κ (σ,v)
  have hc : Continuous f.uncurry :=
    (F.continuous.comp (continuous_fillRegion S)).mul κ.continuous
  rw [h F]
  exact integral_integral_swap (f := f) (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- The conditional mean given finitely many spins is the posterior reading. -/
theorem given_eq_posterior {κ : C(SpinConfiguration N × Pattern N S,ℝ)} (hκ : ∀ p, 0 < κ p)
    (h : Resampled κ μ) (F : C(SpinConfiguration N,ℝ)) :
    μ.toMeasure[⇑F | observed N (S : Set Site)] =ᵐ[μ.toMeasure] posterior κ F μ := by
  let κ' : C(Unit × SpinConfiguration N × Pattern N S,ℝ) := κ.comp ⟨Prod.snd,continuous_snd⟩
  have hc : Continuous (posterior κ F μ) := (continuous_posterior κ' (fun p => hκ p.2) F).comp
    ((continuous_const (y := ((),μ))).prodMk continuous_id)
  have hd : DependsOn (posterior κ F μ) (S : Set Site) := by
    intro σ τ he
    have hr : (fun i : ↥S => σ i.val) = fun i => τ i.val := funext fun i => he i.val i.property
    rw [posterior,posterior,hr]
  let G : C(SpinConfiguration N,ℝ) := ⟨_,hc⟩
  refine condExp_eq_of_tests (integrable F μ) (integrable G μ)
    (measurable_observed hc.measurable hd) fun H hH => ?_
  refine (integral_pinned h (F*H)).trans (Eq.trans ?_ (integral_pinned h (G*H)).symm)
  refine integral_congr_ae (.of_forall fun v => ?_)
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure μ.toMeasure
  have hh (σ : SpinConfiguration N) : H (fillRegion S σ v) = H (fillRegion S τ v) :=
    hH fun x hx => by simp [fillRegion,Finset.mem_coe.mp hx]
  have hg (σ : SpinConfiguration N) :
      G (fillRegion S σ v) = pinned κ F μ v / pinned κ 1 μ v := by
    have he : (fun j : ↥S => fillRegion S σ v j.val) = v := by
      funext j
      simp [fillRegion]
    change posterior κ F μ _ = _
    rw [posterior,he]
  have h₁ : pinned κ (F*H) μ v = pinned κ F μ v * H (fillRegion S τ v) := by
    simp only [pinned,ContinuousMap.mul_apply,hh]
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun σ => by ring)
  have h₂ : pinned κ (G*H) μ v = pinned κ F μ v / pinned κ 1 μ v * H (fillRegion S τ v) *
      pinned κ 1 μ v := by
    simp only [pinned,ContinuousMap.mul_apply,hh]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    refine (congrArg (fun t => t * H (fillRegion S τ v) * κ (σ,v)) (hg σ)).trans ?_
    change _ * κ (σ,v) = _ * (1 * κ (σ,v))
    rw [one_mul]
    rfl
  rw [h₁,h₂]
  field_simp [(pinned_pos hκ μ v).ne']

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
