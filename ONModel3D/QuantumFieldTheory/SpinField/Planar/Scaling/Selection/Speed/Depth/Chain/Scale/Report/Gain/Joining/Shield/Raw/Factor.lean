module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Join
import Mathlib.Tactic.Ring

/-! Apply the same exchange to a pair of tilted laws or to a tilted
and a reference law. In the mixed case the modified factors are
already fixed by the local letter evidence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Frontier (Ordered)
open scoped Classical ENNReal

variable {Λ S : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {R : Finset I} {K : Ordered I A (Pattern 2 Λ)}
    {D F : Evidence (∀ i, A i)} {x y u v : Draw Λ (∀ i, A i)}

namespace Exchange


variable {w b : Weight Λ (∀ i, A i)} {l r : ℝ}
    {t : Tilt (Draw Λ (∀ i, A i)) l r}
    {f g : Draw Λ (∀ i, A i) → ℝ≥0∞}

def Carries (w : Weight Λ (∀ i, A i)) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (K : Ordered I A (Pattern 2 Λ)) (f : Draw Λ (∀ i, A i) → ℝ≥0∞) : Prop :=
  ∀ x, w.value x = ENNReal.ofReal (density ν K.law x) * f x

theorem original_carries (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hk : ∀ i w, Measurable fun η => (K.kernel i η w).mass (w i)) :
    Carries (original ν (measurable_law hk)) ν K (fun _ => 1) :=
  fun _ => (mul_one _).symm

omit [∀ i, MeasurableSingletonClass (A i)] in
theorem tilt_carries (hw : Carries w ν K f) [IsProbabilityMeasure w.law]
    (t : Tilt (Draw Λ (∀ i, A i)) l r) :
    Carries (t.weight w) ν K (fun x => f x * ENNReal.ofReal
      (t.factor x / ∫ z, t.factor z ∂w.law)) := by
  intro x
  simp only [Tilt.weight,hw x,mul_assoc]

structure Fits (D F : Evidence (∀ i, A i)) (x y : Draw Λ (∀ i, A i))
    (S : Finset Site) (R : Finset I) (K : Ordered I A (Pattern 2 Λ)) : Prop where
  aligned : Aligned D F x y S
  collar : Collar D F x y S
  left : ∀ u v, D.same x u → F.same y v → D.code x.2 (patch R u.2 v.2)
  right : ∀ u v, D.same x u → F.same y v → F.code y.2 (patch R v.2 u.2)
  rows : ∀ u v, D.same x u → F.same y v → Rows K S R u v ∧ Rows K S R v u

theorem Fits.trade {C : Type} {a : Draw Λ (∀ i, A i) → C}
    (h : Fits D F x y S R K) (hν : IsFreeBoundaryState betaChi ν)
    (hw : Carries w ν K f) (hb : Carries b ν K g)
    (hf : ∀ u v, D.same x u → F.same y v →
      f (splice S R u v)*g (splice S R v u) = f u*g v)
    (ha : ∀ u v, D.same x u → F.same y v → a (splice S R u v) = a v) :
    (block S R).Trades w b D F x y a := by
  refine Swaps.trade (k := couple R) (hk := twice R) ?_ h.aligned
  intro u v hu hv
  refine ⟨h.aligned.keep hu hv (h.left _ _ hu hv),
    h.aligned.flip.keep hv hu (h.right _ _ hu hv),?_,ha _ _ hu hv⟩
  obtain ⟨h₁,h₂⟩ := h.rows _ _ hu hv
  have ht := h.collar.product hν hu hv h₁ h₂
  change w.value (splice S R u v) * b.value (splice S R v u) = _
  simp only [hw _,hb _]
  rw [mul_mul_mul_comm,hf _ _ hu hv,← ENNReal.ofReal_mul (density_pos _).le,
    ht,ENNReal.ofReal_mul (density_pos _).le,mul_mul_mul_comm]

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
