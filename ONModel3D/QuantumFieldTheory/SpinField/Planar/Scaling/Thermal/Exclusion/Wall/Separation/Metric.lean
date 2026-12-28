module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Access

/-! Compare different magnetic approximations to a fixed event.
Their lattice distance has the exact continuum limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {E : Set (I → ℝ)}

theorem event_distance (F : Decision I) (he : MeasurableSet E) :
    F.cost (μ.restrict Eᶜ) (μ.restrict E) = ∫ x, |E.indicator 1 x - F.read x| ∂μ := by
  have hi : Integrable (fun x => |E.indicator 1 x - F.read x|) μ := (((integrable_const (1:ℝ)).indicator he).sub (F.first μ)).abs
  rw [Decision.cost,← integral_add_compl he hi,add_comm]
  refine congrArg₂ (· + ·) (setIntegral_congr_fun he ?_) (setIntegral_congr_fun he.compl ?_)
  · intro x hx
    simp only [Set.indicator_of_mem hx,Pi.one_apply,abs_of_nonneg (sub_nonneg.mpr (F.bound x).2)]
  intro x hx
  simp only [Set.indicator_of_notMem hx,zero_sub,abs_neg,abs_of_nonneg (F.bound x).1]

theorem event_triangle (F G : Decision I) (he : MeasurableSet E) :
    (∫ x, |F.read x - G.read x| ∂μ) ≤
      F.cost (μ.restrict Eᶜ) (μ.restrict E) + G.cost (μ.restrict Eᶜ) (μ.restrict E) := by
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator he
  have h₁ : Integrable (fun x => |E.indicator 1 x - F.read x|) μ := (hi.sub (F.first μ)).abs
  have h₂ : Integrable (fun x => |E.indicator 1 x - G.read x|) μ := (hi.sub (G.first μ)).abs
  rw [event_distance F he,event_distance G he,← integral_add h₁ h₂]
  refine integral_mono (((F.first μ).sub (G.first μ)).abs) (h₁.add h₂) fun x => ?_
  change |F.read x - G.read x| ≤ |E.indicator 1 x - F.read x| + |E.indicator 1 x - G.read x|
  rw [abs_sub_comm _ (F.read x)]
  exact abs_sub_le ..

private theorem difference_one (F G : Decision I) (z : I → ℝ) :
    (F.difference G zero_lt_one).read z = |F.read z - G.read z| := by
  rw [Decision.read_difference,div_one,min_eq_right]
  exact abs_le.mpr (by
    constructor <;> linarith only [(F.bound z).1,(F.bound z).2,(G.bound z).1,(G.bound z).2])

theorem record_distance (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (g : I → Annulus t) (F G : Decision I) :
    Tendsto (fun i => loss vacuum ((F.pull g).lattice h (j i)) ((G.pull g).lattice h (j i))) l
      (𝓝 (∫ x, |F.read x - G.read x| ∂record g Q)) := by
  have ht := record_limit h hν hS hj g (F.difference G zero_lt_one)
  simp_rw [difference_one] at ht
  refine ht.congr fun i => integral_congr_ae (.of_forall fun σ => ?_)
  exact difference_one F G ((Annulus.read t (Window.normalized h (j i) σ)) ∘ g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
