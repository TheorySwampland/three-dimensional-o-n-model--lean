module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Metric

/-! Realize the product of two magnetic scores as a single test and
estimate the effect of replacing one factor by an event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}

def product (F G : Decision I) : Decision I where
  count := F.count + G.count
  label := Fin.append F.label G.label
  score := ⟨fun z => F.score (z ∘ Fin.castAdd G.count) * G.score (z ∘ Fin.natAdd F.count),
    (F.score.continuous.comp (continuous_pi fun _ => continuous_apply _)).mul
      (G.score.continuous.comp (continuous_pi fun _ => continuous_apply _))⟩
  range _ := ⟨mul_nonneg (F.range _).1 (G.range _).1,
    (mul_le_of_le_one_right (F.range _).1 (G.range _).2).trans (F.range _).2⟩

theorem read_product (F G : Decision I) (z : I → ℝ) :
    (product F G).read z = F.read z * G.read z := by
  have ha : select (Fin.append F.label G.label) z ∘ Fin.castAdd G.count = select F.label z := by
    funext i
    simp [select]
  have hb : select (Fin.append F.label G.label) z ∘ Fin.natAdd F.count = select G.label z := by
    funext i
    simp [select]
  change F.score (select (Fin.append F.label G.label) z ∘ Fin.castAdd G.count) *
    G.score (select (Fin.append F.label G.label) z ∘ Fin.natAdd F.count) = _
  rw [ha,hb]
  rfl

theorem record_product (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (g : I → Annulus t) (F G : Decision I) :
    Tendsto (fun i => ∫ σ, (F.pull g).lattice h (j i) σ * (G.pull g).lattice h (j i) σ ∂vacuum) l
      (𝓝 (∫ x, F.read x * G.read x ∂record g Q)) := by
  have ht := record_limit h hν hS hj g (product F G)
  simp_rw [read_product] at ht
  refine ht.congr fun i => integral_congr_ae (.of_forall fun σ => ?_)
  exact read_product F G ((Annulus.read t (Window.normalized h (j i) σ)) ∘ g)

theorem event_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} (he : MeasurableSet E) {X Y : Ω → ℝ} (hx : Integrable X μ)
    (hy : Integrable Y μ) (hb : ∀ x, Y x ∈ Set.Icc (0:ℝ) 1) :
    |(∫ x in E, Y x ∂μ) - ∫ x, X x * Y x ∂μ| ≤ ∫ x, |E.indicator 1 x - X x| ∂μ := by
  have h₁ := hy.indicator he
  have h₂ := hx.mul_bdd hy.aestronglyMeasurable (c := 1)
    (.of_forall fun x => (Real.norm_of_nonneg (hb x).1).trans_le (hb x).2)
  rw [← integral_indicator he,← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono (h₁.sub h₂).abs (((integrable_const (1:ℝ)).indicator he).sub hx).abs
    fun x => ?_
  change |E.indicator Y x - X x * Y x| ≤ |E.indicator 1 x - X x|
  have h₃ : E.indicator Y x = E.indicator 1 x * Y x := by
    by_cases hm : x ∈ E <;> simp [hm]
  rw [h₃,← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((abs_of_nonneg (hb x).1).trans_le (hb x).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
