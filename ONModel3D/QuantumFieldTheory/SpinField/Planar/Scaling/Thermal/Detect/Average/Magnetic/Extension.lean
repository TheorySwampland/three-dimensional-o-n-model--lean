module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Factorization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Updating a thermal posterior when an extra set of angles is read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open ProbabilityTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) (P : Finset Site)

variable (β) in
def reading : Measure (Pattern 2 P) :=
  (state β ν X U J D A p).toMeasure.map (LayerBridge.Exterior.read P)

instance : IsProbabilityMeasure (reading β ν X U J D A p P) := by
  unfold reading
  infer_instance

variable (β) in
def angleLaw : ProbabilityMeasure (Pattern 2 P) :=
  ⟨reading β ν X U J D A p P,inferInstance⟩

variable (β) in
def refined (e : Pattern 2 P) : Channel.State :=
  state β ν X U (J ∪ P) D A (fill P (p,e))

theorem refined_measurable :
    Measurable fun e => (refined β ν X U J D A p P e).toMeasure :=
  (state_measurable ν X U (J ∪ P) D A).comp
    ((measurable_fill P).comp (measurable_prodMk_left (x := p)))

variable (β) in
def update : Kernel (Pattern 2 P) Channel.Field :=
  ⟨fun e => (refined β ν X U J D A p P e).toMeasure,refined_measurable ..⟩

instance : IsMarkovKernel (update β ν X U J D A p P) :=
  ⟨fun e => (refined β ν X U J D A p P e).property⟩

theorem update_apply (e : Pattern 2 P) :
    update β ν X U J D A p P e =
      (state β ν X U (J ∪ P) D A (fill P (p,e))).toMeasure := rfl

theorem refined_read (e : Pattern 2 P) {f : Pattern 2 P → ℝ} (hf : Measurable f) :
    (∫ σ, f (LayerBridge.Exterior.read P σ) ∂(refined β ν X U J D A p P e).toMeasure) = f e := by
  have hm : Measurable fun σ : Channel.Field => f (LayerBridge.Exterior.read P σ) :=
    hf.comp (LayerBridge.Exterior.continuous_read P).measurable
  rw [refined,integral_state ν X U (J ∪ P) D A _ hm]
  simp only [read_fill,integral_mul_const,posterior_mass,one_mul]

variable {U J P}

theorem integral_split (hP : P ⊆ U \ J) {f : Channel.Field → ℝ} (hf : Continuous f) :
    (∫ σ, f σ ∂(state β ν X U J D A p).toMeasure) =
      ∫ e, nextDensity β ν X U J D A p P e *
        (∫ σ, f σ ∂(refined β ν X U J D A p P e).toMeasure) ∂reference 2 P := by
  have he := mass_split (β := β) ν X U J D A p hP hf
  rw [mass_average ν X U J D A p hf.measurable] at he
  apply mul_left_cancel₀ (density_pos (β := β) ν X U J D A p).ne'
  rw [he, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  dsimp only
  rw [mass_average ν X U (J ∪ P) D A _ hf.measurable, ← mul_assoc, nextDensity,
    mul_div_cancel₀ _ (density_pos ..).ne']
  rfl

theorem integral_reading (hP : P ⊆ U \ J) {f : Pattern 2 P → ℝ} (hf : Continuous f) :
    (∫ e, f e ∂reading β ν X U J D A p P) =
      ∫ e, nextDensity β ν X U J D A p P e * f e ∂reference 2 P := by
  rw [reading,integral_map_of_stronglyMeasurable (LayerBridge.Exterior.continuous_read P).measurable hf.stronglyMeasurable]
  have ht : Continuous fun σ : Channel.Field => f (LayerBridge.Exterior.read P σ) := hf.comp (LayerBridge.Exterior.continuous_read P)
  rw [integral_split ν X D A p hP ht]
  simp only [refined_read ν X U J D A p P _ hf.measurable]

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) {U J Z Q : Finset Site} (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample)

theorem nextDensity_comm (U J : Finset Site) (h : Disjoint Z Q)
    (z : Pattern 2 Z) (x : Pattern 2 Q) :
    nextDensity β ν X U J D A p Z z *
        nextDensity β ν X U (J ∪ Z) D A (fill Z (p,z)) Q x =
      nextDensity β ν X U J D A p Q x *
        nextDensity β ν X U (J ∪ Q) D A (fill Q (p,x)) Z z := by
  have hr (a b c : ℝ) (ha : 0 < a) : a / b * (c / a) = c / b := by
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ ha.ne']
  unfold nextDensity
  rw [hr _ _ _ (density_pos ..),hr _ _ _ (density_pos ..),fill_comm p h,
    show J ∪ Z ∪ Q = J ∪ Q ∪ Z by ac_rfl]

theorem average_nextDensity (hz : Z ⊆ U \ J) (h : Disjoint Z Q) (x : Pattern 2 Q) :
    (∫ z, nextDensity β ν X U J D A p Z z *
        nextDensity β ν X U (J ∪ Z) D A (fill Z (p,z)) Q x ∂reference 2 Z) =
      nextDensity β ν X U J D A p Q x := by
  have hz' : Z ⊆ U \ (J ∪ Q) := fun i hi =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (hz hi)).1, fun hk => (mem_sdiff.mp (hz hi)).2
      ((mem_union.mp hk).resolve_right (disjoint_left.mp h hi))⟩
  simp_rw [nextDensity_comm ν X D A p U J h]
  rw [integral_const_mul,nextDensity_mass ν X U (J ∪ Q) D A (fill Q (p,x)) hz',mul_one]

theorem average_prediction (hz : Z ⊆ U \ J) (j : Tag) (i : Fin 2) :
    (∫ z, nextDensity β ν X U J D A p Z z *
        prediction β ν X U (J ∪ Z) D A (fill Z (p,z)) j i ∂reference 2 Z) =
      prediction β ν X U J D A p j i :=
  (integral_split ν X D A p hz
    ((Relay.continuous_clipped i).comp (Relay.continuous_reading j.2.1 j.2.2))).symm

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open ProbabilityTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

variable (ν : Channel.State) (X : ℝ) {U J P : Finset Site} (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample)

theorem reading_eq (hP : P ⊆ U \ J) :
    reading β ν X U J D A p P =
      (reference 2 P).withDensity fun e => ENNReal.ofReal (nextDensity β ν X U J D A p P e) := by
  have hc := nextDensity_continuous (β := β) ν X U J D A p P
  have hi : Integrable (nextDensity β ν X U J D A p P) (reference 2 P) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_reading ν X D A p hP F.continuous,
    integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun e => by
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (nextDensity_pos ..).le])

theorem integral_reading_density (hP : P ⊆ U \ J) (f : Pattern 2 P → ℝ) :
    (∫ e, f e ∂reading β ν X U J D A p P) =
      ∫ e, nextDensity β ν X U J D A p P e * f e ∂reference 2 P := by
  rw [reading_eq ν X D A p hP,integral_withDensity_eq_integral_toReal_smul
    (nextDensity_continuous ..).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun e => by
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (nextDensity_pos ..).le])

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end
