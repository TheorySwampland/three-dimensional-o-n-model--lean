module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Discrete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Event

/-! Test a countable angular label against a table of actual magnetic
coordinates on the same realization. Mixed weak limits suffice for
strong realization of all label events. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [MeasurableSpace Γ]
  {l : Filter ι} {j : ι → ℕ} {t : ℝ} {D : ι → Set Site} {L : ι → Spin → Γ}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ}

def record (g : I → Annulus t) (Q : FieldLaw 2) :=
  Q.toMeasure.map (fun ω i => ω (g i).val)

theorem record_measurable (g : I → Annulus t) :
    Measurable (fun (ω : Field 2) i => ω (g i).val) :=
  Measurable.of_eval fun _ => (continuous_eval_const _).measurable

instance (g : I → Annulus t) (Q : FieldLaw 2) : IsProbabilityMeasure (record g Q) :=
  (Measure.isProbabilityMeasure_map_iff (record_measurable g).aemeasurable).mpr inferInstance

def Supported (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (D : ι → Set Site) (g : I → Annulus t) : Prop :=
  ∀ k, ∀ᶠ i in l, DependsOn (fun σ => Window.normalized h (j i) σ (g k).val) (D i)

theorem Supported.decision (hs : Supported h l j D g) (F : Decision I) :
    ∀ᶠ i in l, DependsOn ((F.pull g).lattice h (j i)) (D i) := by
  have ht := eventually_all.mpr fun a : Fin F.count => hs (F.label a)
  filter_upwards [ht] with i hi σ τ he
  exact congrArg F.score (funext fun a => hi a he)

theorem record_limit (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (g : I → Annulus t) (F : Decision I) :
    Tendsto (fun i => ∫ σ, (F.pull g).lattice h (j i) σ ∂vacuum) l
      (𝓝 (∫ x, F.read x ∂record g Q)) := by
  have ht := (F.pull g).plain h hν hS hj
  rw [integral_map (Annulus.read_measurable _).aemeasurable
    (F.pull g).measurable.aestronglyMeasurable] at ht
  rw [record, integral_map (record_measurable g).aemeasurable F.measurable.aestronglyMeasurable]
  exact ht

/-- A single finite mixed reading is tested at a time. The limiting
label is a measurable function of the given local magnetic table. -/
structure Table (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (g : I → Annulus t) (L : ι → Spin → Γ) (b : (I → ℝ) → Γ) : Prop where
  observed : ∀ i, Measurable (L i)
  measurable : Measurable b
  mixed : ∀ k, ∀ F : Decision I,
    Tendsto (fun i => ∫ σ in {σ | L i σ = k}, (F.pull g).lattice h (j i) σ ∂vacuum) l
      (𝓝 (∫ x in {x | b x = k}, F.read x ∂record g Q))

namespace Table

theorem marginal (ha : Table h l j g L b) (k : Γ) :
    Tendsto (fun i => vacuum.real {σ | L i σ = k}) l
      (𝓝 ((record g Q).real {x | b x = k})) := by
  have he (n : ℕ) (σ : Spin) : ((Decision.one I).pull g).lattice h n σ = 1 := rfl
  simpa only [he,Decision.read_one,setIntegral_const,smul_eq_mul,mul_one] using
    ha.mixed k (Decision.one I)

theorem tight [Countable Γ] [MeasurableSingletonClass Γ] (ha : Table h l j g L b) :
    Tight l L := Tight.of_marginal ha.observed ha.measurable ha.marginal

private theorem exact_loss {E : Set Spin} (he : MeasurableSet E) {F : Reading} (hf : Valid F) :
    loss vacuum (E.indicator 1) F =
      ((∫ σ, F σ ∂vacuum) - ∫ σ in E, F σ ∂vacuum) +
        (vacuum.real E - ∫ σ in E, F σ ∂vacuum) := by
  rw [← setIntegral_compl he (hf.int vacuum)]
  have hi := ((show Valid (1 : Reading) from
    ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask he).gap hf
  unfold loss
  rw [← integral_add_compl he (hi.int vacuum),add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply setIntegral_congr_fun he.compl
    intro σ hσ
    dsimp only
    rw [Set.indicator_of_notMem hσ,zero_sub,abs_neg,abs_of_nonneg (hf.2 σ).1]
  · have ht : (∫ σ in E, 1 - F σ ∂vacuum) =
        vacuum.real E - ∫ σ in E, F σ ∂vacuum := by
      rw [integral_sub (integrable_const _) (hf.int vacuum).integrableOn,
        setIntegral_const,smul_eq_mul,mul_one]
    refine Eq.trans (setIntegral_congr_fun he ?_) ht
    intro σ hσ
    dsimp only
    rw [Set.indicator_of_mem hσ,Pi.one_apply,abs_of_nonneg (sub_nonneg.mpr (hf.2 σ).2)]

variable [MeasurableSingletonClass Γ]

theorem cost (ha : Table h l j g L b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (k : Γ) (F : Decision I) :
    Tendsto (fun i => loss vacuum (entry L k i) ((F.pull g).lattice h (j i))) l
      (𝓝 (F.cost ((record g Q).restrict {x | b x = k}ᶜ)
        ((record g Q).restrict {x | b x = k}))) := by
  have hb : MeasurableSet {x | b x = k} := ha.measurable (measurableSet_singleton k)
  rw [Decision.cost,setIntegral_compl hb (F.first _),integral_sub (integrable_const _)
    (F.first _),setIntegral_const,smul_eq_mul,mul_one]
  refine (((record_limit h hν hS hj g F).sub (ha.mixed k F)).add
    ((ha.marginal k).sub (ha.mixed k F))).congr fun i => ?_
  exact (exact_loss (ha.observed i (measurableSet_singleton k))
    (lattice_valid h hS (F.pull g) (j i))).symm

theorem strong (ha : Table h l j g L b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hs : Supported h l j D g) (k : Γ) :
    Strong h l j t D (entry L k) := by
  intro ε hε
  obtain ⟨F,hF⟩ := Decision.event (μ := record g Q) (ha.measurable (measurableSet_singleton k)) hε
  exact ⟨F.pull g,(hs.decision F).and ((ha.cost hν hS hj k F).eventually_lt_const hF)⟩

end Table
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
