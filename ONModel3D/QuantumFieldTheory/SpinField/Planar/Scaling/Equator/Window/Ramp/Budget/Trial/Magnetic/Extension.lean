module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Split

/-! # Reading a further true-spin window

The new report is distributed according to the marginal of the old
posterior. The updated state fixes its observed angles and preserves
the original Gaussian and magnetic records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open ProbabilityTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) (P : Finset Site)

def reading : Measure (Pattern 2 P) :=
  (state ν X U J D A p).toMeasure.map (read P)

instance : IsProbabilityMeasure (reading ν X U J D A p P) := by
  unfold reading
  infer_instance

def angleLaw : ProbabilityMeasure (Pattern 2 P) :=
  ⟨reading ν X U J D A p P,inferInstance⟩

def refined (e : Pattern 2 P) : Channel.State :=
  state ν X U (J ∪ P) D A (fill P (p,e))

theorem refined_measurable :
    Measurable fun e => (refined ν X U J D A p P e).toMeasure :=
  (state_measurable ν X U (J ∪ P) D A).comp
    ((measurable_fill P).comp (measurable_prodMk_left (x := p)))

def update : Kernel (Pattern 2 P) Channel.Field :=
  ⟨fun e => (refined ν X U J D A p P e).toMeasure,refined_measurable ..⟩

instance : IsMarkovKernel (update ν X U J D A p P) :=
  ⟨fun e => (refined ν X U J D A p P e).property⟩

theorem update_apply (e : Pattern 2 P) :
    update ν X U J D A p P e =
      (state ν X U (J ∪ P) D A (fill P (p,e))).toMeasure := rfl

theorem read_fill (η : Pattern 2 (U \ (J ∪ P))) (e : Pattern 2 P) :
    read P (fillRegion (U \ (J ∪ P)) (fill P (p,e)).1.1 η) = e := by
  funext i
  simp [LayerBridge.Exterior.read,fill,White.fill,fillRegion,i.property]

theorem refined_read (e : Pattern 2 P) {f : Pattern 2 P → ℝ} (hf : Measurable f) :
    (∫ σ, f (read P σ) ∂(refined ν X U J D A p P e).toMeasure) = f e := by
  have hm : Measurable fun σ : Channel.Field => f (read P σ) :=
    hf.comp (continuous_read P).measurable
  rw [refined,integral_state ν X U (J ∪ P) D A _ hm]
  simp only [read_fill,integral_mul_const,posterior_mass,one_mul]

variable {U J P}

theorem integral_split (hP : P ⊆ U \ J) {f : Channel.Field → ℝ} (hf : Continuous f) :
    (∫ σ, f σ ∂(state ν X U J D A p).toMeasure) =
      ∫ e, nextDensity ν X U J D A p P e *
        (∫ σ, f σ ∂(refined ν X U J D A p P e).toMeasure) ∂reference 2 P := by
  have he := mass_split ν X U J D A p hP hf
  rw [mass_average ν X U J D A p hf.measurable] at he
  apply mul_left_cancel₀ (density_pos ν X U J D A p).ne'
  rw [he, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  dsimp only
  rw [mass_average ν X U (J ∪ P) D A _ hf.measurable, ← mul_assoc, nextDensity,
    mul_div_cancel₀ _ (density_pos ..).ne']
  rfl

theorem integral_reading (hP : P ⊆ U \ J) {f : Pattern 2 P → ℝ} (hf : Continuous f) :
    (∫ e, f e ∂reading ν X U J D A p P) =
      ∫ e, nextDensity ν X U J D A p P e * f e ∂reference 2 P := by
  rw [reading,integral_map_of_stronglyMeasurable (continuous_read P).measurable hf.stronglyMeasurable]
  have ht : Continuous fun σ : Channel.Field => f (read P σ) := hf.comp (continuous_read P)
  rw [integral_split ν X D A p hP ht]
  simp only [refined_read ν X U J D A p P _ hf.measurable]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
