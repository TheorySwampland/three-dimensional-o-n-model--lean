module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Budget
import Mathlib.Tactic.Ring
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Wall
import ONModel3D.StatisticalMechanics.LayerBridge.Update

/-! Recover comparison of the two actual angle densities from
nonnegative product observations, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics NonGaussian
open PhaseDiagram (joinSpins joinSpins_left joinSpins_right integral_joinSpins)
open LayerBridge.Exterior (read)
open CenterPlane (le_of_density_tests)

namespace Density
open Scaling.Equator.Window.Ramp.Budget.Density

variable {ν μ ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {V W : Finset Site} {b : ℝ}

def marginal (h : ResamplesWindow β V ν) : Density V :=
  ⟨windowDensity 2 V (β,ν),windowDensity_pos _ _,integral_windowDensity_one h⟩

variable (β) in
def joint (ν : ProbabilityMeasure (SpinConfiguration 2)) (hd : Disjoint V W) :
    C(Pattern 2 V × Pattern 2 W,ℝ) :=
  (windowDensity 2 (V ∪ W) (β,ν)).comp
    ⟨PhaseDiagram.joinSpins 2 (Equiv.Finset.union _ _ hd), LayerChain.continuous_joinSpins _⟩

theorem joint_read (hd : Disjoint V W) (σ : SpinConfiguration 2) :
    joint β ν hd (LayerBridge.Exterior.read V σ,LayerBridge.Exterior.read W σ) = actual β ν (V ∪ W) σ := by
  let e : ↥V ⊕ ↥W ≃ ↥(V ∪ W) := Equiv.Finset.union _ _ hd
  have he : PhaseDiagram.joinSpins 2 e (LayerBridge.Exterior.read V σ,LayerBridge.Exterior.read W σ) = LayerBridge.Exterior.read (V ∪ W) σ := by
    funext i
    obtain ⟨i|i,rfl⟩ := e.surjective i
    · rw [PhaseDiagram.joinSpins_left];rfl
    rw [PhaseDiagram.joinSpins_right];rfl
  exact congrArg (windowDensity 2 (V ∪ W) (β,ν)) he

theorem joint_integral (hd : Disjoint V W) (h : ResamplesWindow β (V ∪ W) ν)
    (F : C(Pattern 2 V,ℝ)) (G : C(Pattern 2 W,ℝ)) :
    (∫ σ, observe F σ * observe G σ ∂ν.toMeasure) =
      ∫ y, G y * ∫ x, F x * joint β ν hd (x,y) ∂reference 2 V ∂reference 2 W := by
  let e : ↥V ⊕ ↥W ≃ ↥(V ∪ W) := Equiv.Finset.union _ _ hd
  let T : C(Pattern 2 (V ∪ W),ℝ) :=
    ⟨fun η => F (fun i => η (e (.inl i))) * G (fun i => η (e (.inr i))),
      (F.continuous.comp (continuous_pi fun i => continuous_apply (e (.inl i)))).mul
        (G.continuous.comp (continuous_pi fun i => continuous_apply (e (.inr i))))⟩
  have hc := T.continuous.mul (windowDensity 2 (V ∪ W) (β,ν)).continuous
  have hi := hc.integrable_of_hasCompactSupport
    (μ := reference 2 (V ∪ W)) (.of_compactSpace _)
  change (∫ σ, observe T σ ∂ν.toMeasure) = _
  rw [integral_windowDensity h]
  refine (PhaseDiagram.integral_joinSpins e hi).trans ?_
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have ht : T (PhaseDiagram.joinSpins 2 e (x,y)) = F x * G y := by
    exact congrArg₂ (· * ·) (congrArg F (funext (PhaseDiagram.joinSpins_left e x y)))
      (congrArg G (funext (PhaseDiagram.joinSpins_right e x y)))
  change T (PhaseDiagram.joinSpins 2 e (x,y)) * joint β ν hd (x,y) = G y * (F x * joint β ν hd (x,y))
  rw [ht,mul_comm (F x),mul_assoc]

theorem pointwise (hd : Disjoint V W) (h : ResamplesWindow β (V ∪ W) ν)
    {p : Density V} {q : Density W} (ht : Tests ν p q b) (x : Pattern 2 V) (y : Pattern 2 W) :
    joint β ν hd (x,y) ≤ Real.exp b * p.f x * q.f y := by
  have : (reference 2 V).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥V => sphereLaw 2)
  have : (reference 2 W).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥W => sphereLaw 2)
  refine CenterPlane.le_of_density_tests (reference 2 V)
    ((joint β ν hd).continuous.comp (continuous_id.prodMk (continuous_const (y := y))))
    ((continuous_const.mul p.f.continuous).mul continuous_const) ?_ x
  intro F hF
  let R := Real.exp b * ∫ z, F z * p.f z ∂reference 2 V
  have hc : Continuous (fun w => ∫ z, F z * joint β ν hd (z,w) ∂reference 2 V) := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := reference 2 V) (f := fun w z => F z * joint β ν hd (z,w))
      ((F.continuous.comp continuous_snd).mul
        ((joint β ν hd).continuous.comp continuous_swap)) isCompact_univ
  have he : (∫ z, F z * joint β ν hd (z,y) ∂reference 2 V) ≤ R * q.f y := by
    refine CenterPlane.le_of_density_tests (reference 2 W) hc
      (continuous_const.mul q.f.continuous) ?_ y
    intro G hG
    change _ ≤ ∫ w, G w * (R * q.f w) ∂reference 2 W
    simp_rw [mul_left_comm (G _) R]
    rw [integral_const_mul,← joint_integral hd h]
    exact ht F G hF hG
  refine he.trans_eq ?_
  change R * q.f y = ∫ z, F z * (Real.exp b * p.f z * q.f y) ∂reference 2 V
  simp_rw [← mul_assoc (F _) _ (q.f y),mul_left_comm (F _) (Real.exp b)]
  rw [integral_mul_const,integral_const_mul]

theorem of_tests (hd : Disjoint V W) (h : ResamplesWindow β (V ∪ W) ν)
    {p : Density V} {q : Density W} (ht : Tests ν p q b) :
    Nonempty (Split β ν V W b) := by
  refine ⟨p,q,fun σ => ?_⟩
  rw [← joint_read hd]
  exact pointwise hd h ht _ _

theorem of_laws (hd : Disjoint V W) (h : ResamplesWindow β (V ∪ W) ν)
    (hμ : ResamplesWindow β V μ) (hξ : ResamplesWindow β W ξ)
    (ht : ∀ (F : C(Pattern 2 V,ℝ)) (G : C(Pattern 2 W,ℝ)),
      (∀ x, 0 ≤ F x) → (∀ y, 0 ≤ G y) →
      (∫ σ, observe F σ * observe G σ ∂ν.toMeasure) ≤
        Real.exp b * (∫ σ, observe F σ ∂μ.toMeasure) * ∫ σ, observe G σ ∂ξ.toMeasure) :
    Nonempty (Split β ν V W b) := by
  apply of_tests hd h (p := marginal hμ) (q := marginal hξ)
  intro F G hF hG
  have he := ht F G hF hG
  rw [integral_windowDensity hμ,integral_windowDensity hξ] at he
  exact he

end Density

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Density

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Density

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics NonGaussian
open LayerBridge (integral_update_le_gate gateDensity gated_self)
open LayerBridge.Surface (InRegion updates_iff)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (neighbors)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U V W J Λ : Finset Site}

theorem in_region (σ : SpinConfiguration 2) (hi : neighborhood U ⊆ Λ) :
    LayerBridge.Surface.InRegion β U (volumeLaw β Λ 0 σ) := by
  intro D hd
  exact LayerBridge.Surface.updates_iff.mpr (integral_resample_of_interior β ((Stress.Fixed.Construction.Displacement.Report.Layer.Ramp.neighbors hd).trans hi) 0 σ)

variable (β) in
def free (W : Finset Site) : Density W where
  f := ⟨fun x => weight β W 0 x / ∫ y, weight β W 0 y ∂reference 2 W,
    (continuous_weight β W 0).div_const _⟩
  pos _ := div_pos (Real.exp_pos _) (partition_pos _ _ _)
  mass := by
    change (∫ x, weight β W 0 x / (∫ y, weight β W 0 y ∂reference 2 W)
      ∂reference 2 W) = 1
    rw [integral_div, div_self (partition_pos _ _ _).ne']

theorem update_product (hd : Disjoint V W) (hj : neighborhood W ⊆ W ∪ J)
    (F : C(Pattern 2 V, ℝ)) (G : C(Pattern 2 W, ℝ))
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ y, 0 ≤ G y) (σ : SpinConfiguration 2) :
    (∫ τ, observe F τ * observe G τ ∂(updateLaw β W σ).toMeasure) ≤
      Real.exp (12 * |β| * J.card) * observe F σ *
        ∫ y, G y * (free β W).f y ∂reference 2 W := by
  have hf (η : Pattern 2 W) : observe F (fillRegion W σ η) = observe F σ := by
    apply congrArg F
    funext i
    exact dite_eq_right (disjoint_left.mp hd i.property)
  have hg (η : Pattern 2 W) : observe G (fillRegion W σ η) = G η := by
    apply congrArg G
    funext i
    exact dite_eq_left i.property
  have he (η : Pattern 2 W) : LayerBridge.gateDensity β W W σ η = (free β W).f η := by
    simp only [LayerBridge.gateDensity, LayerBridge.gated_self]
    rfl
  refine (LayerBridge.integral_update_le_gate β (Subset.refl W) hj (observe F * observe G)
    (fun _ => mul_nonneg (hF _) (hG _)) σ).trans_eq ?_
  simp only [ContinuousMap.mul_apply, hf, hg, he, mul_assoc, integral_const_mul]

theorem energy_tests (hν : LayerBridge.Surface.InRegion β (V ∪ W) ν)
    (hd : Disjoint V W) (hj : neighborhood W ⊆ W ∪ J) :
    Tests ν (marginal (hν V subset_union_left).window) (free β W)
      (12 * |β| * J.card) := by
  intro F G hF hG
  let c := Real.exp (12 * |β| * J.card)
  let z := ∫ y, G y * (free β W).f y ∂reference 2 W
  have hi := (observe F).continuous.integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have ht := ((observe F).continuous.mul (observe G).continuous).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hu := hν W subset_union_right
  refine (hu.integral ht).trans_le ?_
  refine (integral_mono (hu.integrable ht) ((hi.const_mul c).mul_const z)
    (update_product hd hj F G hF hG)).trans_eq ?_
  rw [integral_mul_const, integral_const_mul, integral_windowDensity (hν V subset_union_left).window]
  rfl

theorem energy (hν : LayerBridge.Surface.InRegion β (V ∪ W) ν)
    (hd : Disjoint V W) (hj : neighborhood W ⊆ W ∪ J) :
    Nonempty (Split β ν V W (12 * |β| * J.card)) :=
  of_tests hd (hν _ (Subset.refl _)).window (energy_tests hν hd hj)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Density
end
