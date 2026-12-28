module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Cover
public import ONModel3D.StatisticalMechanics.CenterPlane.PinOrder
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Region
import Mathlib.Tactic.Ring

/-! Recover comparison of the two actual angle densities from
nonnegative product observations. Full support is applied separately
on the two sets, so the result holds even at prescribed configurations
of zero probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget

open MeasureTheory StatisticalMechanics NonGaussian
open PhaseDiagram (joinSpins joinSpins_left joinSpins_right integral_joinSpins)
open LayerBridge.Exterior (read)
open CenterPlane (le_of_density_tests)

namespace Density

variable {ν μ ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {V W : Finset Site} {b : ℝ}

def marginal (h : ResamplesWindow betaChi V ν) : Density V :=
  ⟨windowDensity 2 V (betaChi,ν),windowDensity_pos _ _,integral_windowDensity_one h⟩

def joint (ν : ProbabilityMeasure (SpinConfiguration 2)) (hd : Disjoint V W) :
    C(Pattern 2 V × Pattern 2 W,ℝ) :=
  (windowDensity 2 (V ∪ W) (betaChi,ν)).comp
    ⟨joinSpins 2 (Equiv.Finset.union _ _ hd), LayerChain.continuous_joinSpins _⟩

theorem joint_read (hd : Disjoint V W) (σ : SpinConfiguration 2) :
    joint ν hd (read V σ,read W σ) = actual ν (V ∪ W) σ := by
  let e : ↥V ⊕ ↥W ≃ ↥(V ∪ W) := Equiv.Finset.union _ _ hd
  have he : joinSpins 2 e (read V σ,read W σ) = read (V ∪ W) σ := by
    funext i
    obtain ⟨i|i,rfl⟩ := e.surjective i
    · rw [joinSpins_left];rfl
    rw [joinSpins_right];rfl
  exact congrArg (windowDensity 2 (V ∪ W) (betaChi,ν)) he

theorem joint_integral (hd : Disjoint V W) (h : ResamplesWindow betaChi (V ∪ W) ν)
    (F : C(Pattern 2 V,ℝ)) (G : C(Pattern 2 W,ℝ)) :
    (∫ σ, observe F σ * observe G σ ∂ν.toMeasure) =
      ∫ y, G y * ∫ x, F x * joint ν hd (x,y) ∂reference 2 V ∂reference 2 W := by
  let e : ↥V ⊕ ↥W ≃ ↥(V ∪ W) := Equiv.Finset.union _ _ hd
  let T : C(Pattern 2 (V ∪ W),ℝ) :=
    ⟨fun η => F (fun i => η (e (.inl i))) * G (fun i => η (e (.inr i))),
      (F.continuous.comp (continuous_pi fun i => continuous_apply (e (.inl i)))).mul
        (G.continuous.comp (continuous_pi fun i => continuous_apply (e (.inr i))))⟩
  have hc := T.continuous.mul (windowDensity 2 (V ∪ W) (betaChi,ν)).continuous
  have hi := hc.integrable_of_hasCompactSupport
    (μ := reference 2 (V ∪ W)) (.of_compactSpace _)
  change (∫ σ, observe T σ ∂ν.toMeasure) = _
  rw [integral_windowDensity h]
  refine (integral_joinSpins e hi).trans ?_
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have ht : T (joinSpins 2 e (x,y)) = F x * G y := by
    exact congrArg₂ (· * ·) (congrArg F (funext (joinSpins_left e x y)))
      (congrArg G (funext (joinSpins_right e x y)))
  change T (joinSpins 2 e (x,y)) * joint ν hd (x,y) = G y * (F x * joint ν hd (x,y))
  rw [ht,mul_comm (F x),mul_assoc]

def Tests (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : Density V) (q : Density W)
    (b : ℝ) : Prop :=
  ∀ (F : C(Pattern 2 V,ℝ)) (G : C(Pattern 2 W,ℝ)),
    (∀ x, 0 ≤ F x) → (∀ y, 0 ≤ G y) →
    (∫ σ, observe F σ * observe G σ ∂ν.toMeasure) ≤
      Real.exp b * (∫ x, F x * p.f x ∂reference 2 V) * ∫ y, G y * q.f y ∂reference 2 W

theorem pointwise (hd : Disjoint V W) (h : ResamplesWindow betaChi (V ∪ W) ν)
    {p : Density V} {q : Density W} (ht : Tests ν p q b) (x : Pattern 2 V) (y : Pattern 2 W) :
    joint ν hd (x,y) ≤ Real.exp b * p.f x * q.f y := by
  have : (reference 2 V).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥V => sphereLaw 2)
  have : (reference 2 W).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥W => sphereLaw 2)
  refine le_of_density_tests (reference 2 V)
    ((joint ν hd).continuous.comp (continuous_id.prodMk (continuous_const (y := y))))
    ((continuous_const.mul p.f.continuous).mul continuous_const) ?_ x
  intro F hF
  let R := Real.exp b * ∫ z, F z * p.f z ∂reference 2 V
  have hc : Continuous (fun w => ∫ z, F z * joint ν hd (z,w) ∂reference 2 V) := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := reference 2 V) (f := fun w z => F z * joint ν hd (z,w))
      ((F.continuous.comp continuous_snd).mul
        ((joint ν hd).continuous.comp continuous_swap)) isCompact_univ
  have he : (∫ z, F z * joint ν hd (z,y) ∂reference 2 V) ≤ R * q.f y := by
    refine le_of_density_tests (reference 2 W) hc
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

theorem of_tests (hd : Disjoint V W) (h : ResamplesWindow betaChi (V ∪ W) ν)
    {p : Density V} {q : Density W} (ht : Tests ν p q b) :
    Nonempty (Split ν V W b) := by
  refine ⟨p,q,fun σ => ?_⟩
  rw [← joint_read hd]
  exact pointwise hd h ht _ _

theorem of_laws (hd : Disjoint V W) (h : ResamplesWindow betaChi (V ∪ W) ν)
    (hμ : ResamplesWindow betaChi V μ) (hξ : ResamplesWindow betaChi W ξ)
    (ht : ∀ (F : C(Pattern 2 V,ℝ)) (G : C(Pattern 2 W,ℝ)),
      (∀ x, 0 ≤ F x) → (∀ y, 0 ≤ G y) →
      (∫ σ, observe F σ * observe G σ ∂ν.toMeasure) ≤
        Real.exp b * (∫ σ, observe F σ ∂μ.toMeasure) * ∫ σ, observe G σ ∂ξ.toMeasure) :
    Nonempty (Split ν V W b) := by
  apply of_tests hd h (p := marginal hμ) (q := marginal hξ)
  intro F G hF hG
  have he := ht F G hF hG
  rw [integral_windowDensity hμ,integral_windowDensity hξ] at he
  exact he

end Density
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget
