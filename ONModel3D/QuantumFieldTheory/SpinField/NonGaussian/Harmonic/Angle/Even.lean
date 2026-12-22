module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle.Order
public import NonzeroQFT.AngularDensityUniqueness

/-! The insertion estimate has type strictly less than four. Quarter-turn rigidity and induction give invariance at every even order, including tied coordinate projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle

open Filter MeasureTheory QFTInfra.Foundation Set
open Insertion (Tag eval vector Family)
open Half (Space gram)
open Critical.Rotation (PlaneInvariant Positive Spaced Start chart mirrorPair
  chart_injective prepend chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror planeConfigRotation
  planeRotation rotationConfigEquiv_apply AngularOrderedSplit)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l n : ℕ}
  {i j : Fin 3} {x : Config 2 k} {y : Config 2 l} {t r γ w θ : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (GenericProjectedConfig planeRotation_swap_apply planeConfigRotation_add
   exists_strictMono_time_reindex ae_genericProjectedConfig planeRotation_zero)
open Critical.Rotation (generic_chart chart_eq_of_ae)
open Long.Profile (gain gain_gt gain_lt)
variable [f.NeBot] {h : Limit.Joint ν η f v}
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (isOpen_setOf_injective_config rotationPointEquiv planeRotation_orthogonal)

theorem rotated_injective (hij : i ≠ j) (θ : ℝ) (hx : Function.Injective x) :
    Function.Injective (planeConfigRotation i j hij θ x) :=
  (rotationPointEquiv _ (planeRotation_orthogonal hij θ)).injective.comp hx

theorem Ordered.rigid (ho : Ordered ν η f v k) (h : Limit.Joint ν η f v) (hη : 0 < η)
    (a : Fin k → Tag) (hij : i ≠ j) (hx : GenericProjectedConfig i j x) (θ : ℝ) :
    eval ν f v a (planeConfigRotation i j hij θ x) = eval ν f v a x := by
  let p (s : ℝ) : ℂ := eval ν f v a (planeConfigRotation i j hij s x)
  have hp : Function.Periodic p (Real.pi/2) := by
    intro s
    unfold p
    rw [add_comm s,planeConfigRotation_add]
    exact congrArg Complex.ofReal (quarter h a hij (chart_injective (generic_chart hx hij s)))
  have he := Strip.constant hp (by linarith [gain_lt hη] : 2*gain η < 4)
    (ho.generic h a hij hx) θ
  have hz : planeConfigRotation i j hij 0 x = x := by
    funext r
    simp [planeConfigRotation,rotationConfigEquiv_apply,planeRotation_zero hij]
  unfold p at he
  rw [hz] at he
  exact Complex.ofReal_injective he

theorem Ordered.plane (ho : Ordered ν η f v k) (h : Limit.Joint ν η f v) (hη : 0 < η) :
    PlaneInvariant (realKernel ν f v) k := by
  intro a i j hij θ x hx hy
  refine chart_eq_of_ae (continuous_chart h a)
    (planeConfigRotation i j hij θ).continuous ?_ hx hy
  exact (ae_genericProjectedConfig k i j hij).mono fun _ hh => ho.rigid h hη a hij hh θ

theorem even_chart (h : Limit.Joint ν η f v) (hη : 0 < η) (hη' : η < 1/8) (k : ℕ) :
    PlaneInvariant (realKernel ν f v) (2*k) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero]
    intro l i j hij θ x _ _
    exact congrArg (eval ν f v l) (Subsingleton.elim _ _)
  | succ k ih =>
    rw [Nat.mul_succ]
    exact (ordered h hη hη' k ih).plane h hη

theorem even (h : Limit.Joint ν η f v) (hη : 0 < η) (hη' : η < 1/8) (he : Even k)
    (a : Fin k → Tag) (hij : i ≠ j) (θ : ℝ) (hx : Function.Injective x) :
    eval ν f v a (planeConfigRotation i j hij θ x) = eval ν f v a x := by
  obtain ⟨m,rfl⟩ := even_iff_exists_two_mul.mp he
  have hc : ContinuousOn (eval ν f v a) {X | Function.Injective X} :=
    Cartesian.continuous h _ _ fun _ hy => hy
  have hd := ((even_chart h hη hη' m).ae a i j hij θ)
  exact Measure.eqOn_open_of_ae_eq (f := eval ν f v a ∘ planeConfigRotation i j hij θ)
    (g := eval ν f v a) (ae_restrict_of_ae hd) (isOpen_setOf_injective_config 2 _)
    (hc.comp (planeConfigRotation i j hij θ).continuous.continuousOn
      fun _ hu => rotated_injective hij θ hu) hc hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle
end
