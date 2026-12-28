module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Replica
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Rank
import Mathlib.MeasureTheory.Integral.Prod

/-! The signed synchronous insertion has a polynomial expectation
under the true free XY pair. Its linear coefficient is a weighted
sum of determinants of single-copy readings. The two copies share
the insertion site only in this linear coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Replica

open MeasureTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.FixedCenter.Four
open XY (Charge realTest)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Threshold (betaChi_pos)

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {I J E : Type}

def mean (μ : Measure X) [IsFiniteMeasure μ] : C(X,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  map_smul' c _ := integral_const_mul c _

def cross (f g : C(X,ℝ)) : C(X × X,ℝ) :=
  ⟨fun z => f z.1 * g z.2,(f.continuous.comp continuous_fst).mul
    (g.continuous.comp continuous_snd)⟩

def delta (f : C(X,ℝ)) : C(X × X,ℝ) :=
  ⟨fun z => (f z.1 - f z.2)/2,((f.continuous.comp continuous_fst).sub
    (f.continuous.comp continuous_snd)).div_const _⟩

variable [SecondCountableTopology X]

private theorem independent (μ : Measure X) [IsFiniteMeasure μ] (f g : C(X,ℝ)) :
    mean (μ.prod μ) (cross f g) = mean μ f * mean μ g :=
  integral_prod_mul f g

private theorem factor (μ : Measure X) [IsFiniteMeasure μ] (f g h : C(X,ℝ)) :
    mean (μ.prod μ) (delta f * delta g * cross h h) =
      (mean μ (f*g*h) * mean μ h - mean μ (f*h) * mean μ (g*h)) / 2 := by
  have he : delta f * delta g * cross h h = (1/4:ℝ) •
      (cross (f*g*h) h + cross h (f*g*h) - cross (f*h) (g*h) - cross (g*h) (f*h)) := by
    ext z
    simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,
      ContinuousMap.sub_apply,smul_eq_mul,delta,cross,ContinuousMap.coe_mk]
    ring
  rw [he,map_smul,map_sub,map_sub,map_add,independent,independent,independent,independent,
    smul_eq_mul]
  ring

/-- Each magnetic leg at an endpoint is a real observable on the
finite graph. Missing endpoints are the constant observable one. -/
structure Window (E : Type) where
  volume : Finset Site
  left : E → C((↥volume → Circle),ℝ)
  right : E → C((↥volume → Circle),ℝ)
  size : ℕ
  weight : Fin size → ℝ
  positive : ∀ j, 0 ≤ weight j
  total : ∑ j, weight j = 1
  charge : Fin size → Charge ↥volume
  unit : Fin size → ℝ

namespace Window

variable (W : Window E)

def law :=
  let g := freeGraph betaChi_pos.le W.volume
  Word.law g.charge g.coupling

instance : IsProbabilityMeasure W.law := by unfold law; infer_instance

def coeff (j : Fin W.size) := W.weight j * W.unit j ^ 2

def reading (j : Fin W.size) := W.unit j • realTest (W.charge j) 1

def entry (j : Fin W.size) : MatrixElement E :=
  fun x y => mean W.law
    ((x.elim 1 W.left) * (y.elim 1 W.right) * W.reading j)

def moment (t : ℝ) (x y : E) : ℝ :=
  2 * mean (W.law.prod W.law)
    (delta (W.left x) * delta (W.right y) * insert W.charge W.coeff (t/2))

theorem zero (x y : E) : W.moment 0 x y =
    (∫ z, W.left x z * W.right y z ∂W.law) -
      (∫ z, W.left x z ∂W.law) * (∫ z, W.right y z ∂W.law) := by
  have he : insert W.charge W.coeff (0/2) =
      cross (1 : C(↥W.volume → Circle,ℝ)) 1 := by
    ext z
    simp [insert,cross]
  rw [moment,he,factor,mul_one,mul_one,mul_one]
  have h₁ : mean W.law 1 = 1 := by
    change (∫ _ : ↥W.volume → Circle, (1:ℝ) ∂W.law) = 1
    simp
  rw [h₁,mul_one,mul_div_cancel₀ _ two_ne_zero]
  rfl

def first := ∑ j, W.weight j • cross (W.reading j) (W.reading j)

def second := (1/4:ℝ) • (plus W.charge W.coeff * minus W.charge W.coeff)

private theorem expansion (t : ℝ) :
    insert W.charge W.coeff (t/2) = 1 + t • W.first + (t*t) • W.second := by
  ext z
  obtain ⟨x,y⟩ := z
  have he : W.first (x,y) = ∑ j, W.coeff j * realTest (W.charge j) 1 x *
      realTest (W.charge j) 1 y := by
    simp only [first,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cross,ContinuousMap.coe_mk,reading,coeff,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  simp only [insert,second,ContinuousMap.mul_apply,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,he]
  linear_combination (t/2) * linear W.charge W.coeff x y

def average (x y : E) := ∑ j, W.weight j * wedge (W.entry j) x y

private theorem first_mean (x y : E) :
    mean (W.law.prod W.law) (delta (W.left x) * delta (W.right y) * W.first) =
      W.average x y / 2 := by
  rw [first,Finset.mul_sum,map_sum,average,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm,map_smul,factor,smul_eq_mul,mul_div_assoc]
  congr 2
  simp [wedge,entry]

def variance (x y : E) := 2 * mean (W.law.prod W.law)
  (delta (W.left x) * delta (W.right y) * W.second)

theorem polynomial (t : ℝ) (x y : E) : W.moment t x y =
    W.moment 0 x y + t * W.average x y + (t*t) * W.variance x y := by
  simp only [moment,expansion,zero_mul,zero_smul,add_zero,mul_add,
    mul_one,mul_smul_comm,map_add,map_smul,smul_eq_mul,first_mean,variance]
  ring

theorem derivative (x y : E) :
    (W.moment 1 x y - W.moment (-1) x y) / 2 = W.average x y := by
  rw [polynomial W 1,polynomial W (-1)]
  ring

theorem interpolation (x y : E) (t : ℝ) : W.moment t x y =
    W.moment 0 x y + t * W.average x y +
      (t*t) * ((W.moment 1 x y + W.moment (-1) x y) / 2 - W.moment 0 x y) := by
  rw [polynomial W t,polynomial W 1,polynomial W (-1)]
  ring

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Replica
end
