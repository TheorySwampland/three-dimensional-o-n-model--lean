module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass the single-leg estimate to the product over the support of
one book word. The fixed template budget bounds its length
at every observation depth. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Finset PowerSeries WordJet TreeJet Critical Reference
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (Word)
open scoped Classical

variable {A : Type} {m N j k l : ℕ} {R ρ τ r : Spacing} {p : Site} {D a δ : ℝ}
    {f : Readout A Direction m N j ρ} {g : Readout A ℝ m N j ρ}

structure Leg (p : Site) (τ r : Spacing)
    (f : Readout A Direction m N j ρ) (g : Readout A ℝ m N j ρ)
    (D δ : ℝ) (k : ℕ) (a : ℝ) : Prop where
  price : ∀ x, QFTInfra.Foundation.radius x ≤ 4 → ∀ c o,
    testNorm k a (f (mark p τ r x c) o) ≤ 6*D
  scalar : ∀ x, QFTInfra.Foundation.radius x ≤ 4 → ∀ c o,
    |g (mark p τ r x c) o| ≤ D
  small : ∀ x, QFTInfra.Foundation.radius x ≤ 4 → ∀ c o,
    testNorm k a (f (mark p τ r x c) o - C (g (mark p τ r x c) o)) ≤ δ*(8*D+1)

set_option maxHeartbeats 850000 in
theorem Leg.product (h : Leg p τ r f g D δ k a) (hD : 1 ≤ D) (hd : 0 ≤ δ)
    (w : Word) (x : Fin w.length → Point 2) (hx : ∀ i, QFTInfra.Foundation.radius (x i) ≤ 4)
    (hw : w.length ≤ l) (o : ∀ i, Entry.Output A (array m N j p ρ τ r w x i)) :
    |batch p τ r g w x o| ≤ Entry.limit D l ∧
    testNorm k a (batch p τ r f w x o) ≤ Entry.limit D l ∧
    testNorm k a (batch p τ r f w x o - C (batch p τ r g w x o)) ≤ δ*(8*D+1)*Entry.limit D l := by
  let α := fun i => mark p τ r (x i) (w.label i)
  let u := fun i => f (α i) (o i)
  let v : Fin w.length → Direction := fun i => C (g (α i) (o i))
  have h₁ : 1 ≤ 6*D := by linarith only [hD]
  have hp : ∀ i, testNorm k a (u i) ≤ 6*D := fun i => h.price _ (hx i) _ _
  have hq (i) : testNorm k a (v i) ≤ 6*D := by
    unfold v
    rw [testNorm,WordJet.radius_C,realNorm_eq]
    exact (h.scalar _ (hx i) _ _).trans (by linarith only [hD])
  have ht : testNorm k a 1 ≤ 1 := (test_one k a).le
  have hh (X : Fin w.length → Direction) (hX : ∀ i, testNorm k a (X i) ≤ 6*D) :
      testNorm k a (∏ i, X i) ≤ Entry.limit D l := by
    refine (WordJet.prod_le ht univ X (B := fun _ => 2*(6*D)) fun i _ =>
      (hX i).trans (by linarith only [h₁])).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ (by linarith only [h₁]) hw
  unfold batch
  refine ⟨?_,hh u hp,?_⟩
  · have he := hh v hq
    unfold v α at he
    rwa [← map_prod,testNorm,WordJet.radius_C,realNorm_eq] at he
  rw [map_prod]
  have he : 0 ≤ δ*(8*D+1) := by positivity
  refine (Cut.change (p := u) (q := v) (w := fun _ => 6*D) ht he
    (fun i _ => ⟨hp i,hq i,(h.small _ (hx i) _ _).trans (le_mul_of_one_le_right he h₁)⟩)).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [h₁]) hw) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
