module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the actual reference cube the squared distance of the two
conditional probability tables controls both the near moment and the
remote prediction of the marker after cancelling its magnetic part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale
open Thermal.Exclusion.Wall.Prediction (pin)
open Recovery.Layer.Match Recovery.Letter
open Selection.Observation.Estimate

/-- The radius in the local free test for the conditional letter. -/
def reference (l : ℕ) := 5 * width l

structure Residual (ν : State) (α : ℝ) (l : ℕ) (F : Observable) (B : ℝ) : Prop where
  continuous : Continuous F
  localize : DependsOn F (box l : Set Site)
  square : (∫ σ, F σ ^ 2 ∂(freeCube (reference l)).toMeasure) ≤ B^2
  predict : ∀ R, reference l ≤ R → prediction F R ≤ B * Single.price ν α (reference l) R

variable {ν : State} {α C K A B d ρ M : ℝ} {l : ℕ} {ψ : RealTest}
    {E : Type} [Fintype E] {P Q : Sensor (E × Tag.Bits) 0 l}

private theorem prediction_difference (hl : 1 ≤ l) (hd : 0 ≤ d)
    (ha : Tag.Aligned l P.read) (hb : Tag.Aligned l Q.read)
    (he : (∫ σ, (P.distance Q 0 σ)^2 ∂(freeCube (reference l)).toMeasure) ≤ d^2)
    (i : Fin 2) :
    prediction (Tag.average P i - Tag.average Q i) (reference l) ≤ d := by
  let μ := freeCube (reference l)
  let F := Tag.average P i - Tag.average Q i
  have hf : Continuous F := (ha.vector.continuous i).sub (hb.vector.continuous i)
  have hf' := IsBoundedObservable.of_continuous hf
  have hx : (∫ σ, |F σ|^2 ∂μ.toMeasure) ≤ d^2 :=
    (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (Noise.integrable_square μ P Q 0)
      (.of_forall fun σ => pow_le_pow_left₀ (abs_nonneg (F σ)) (Tag.average_dist P Q i σ) 2)).trans he
  have ht := pair_bound hf.abs (continuous_const (y := (1:ℝ))) hd zero_le_one hx
    (by simp : (∫ _ : SpinConfiguration 2, (1:ℝ)^2 ∂μ.toMeasure) ≤ 1^2)
  refine (prediction_le_integral (by unfold reference width; omega) hf'.1 (hf'.integrable _)).trans ?_
  simpa only [mul_one] using (le_abs_self _).trans ht

private theorem residual_square (hb : Tag.Aligned l Q.read)
    (he : (∫ σ, (P.distance Q 0 σ)^2 ∂(freeCube (reference l)).toMeasure) ≤ d^2)
    (hm : 0 ≤ M) (hr : |ρ-1| ≤ M*d) (i : Fin 2) :
    (∫ σ, (Tag.average P i σ - ρ * Tag.average Q i σ)^2
      ∂(freeCube (reference l)).toMeasure) ≤ (2*(1+M)*d)^2 := by
  let μ := freeCube (reference l)
  have hi := Noise.integrable_square μ P Q 0
  have hh (σ) : (Tag.average P i σ - ρ * Tag.average Q i σ)^2 ≤
      2*(P.distance Q 0 σ)^2 + 2*(M*d)^2 := by
    have hx := abs_sub_le (Tag.average P i σ) (Tag.average Q i σ) (ρ * Tag.average Q i σ)
    rw [abs_sub_comm (Tag.average Q i σ) (ρ * Tag.average Q i σ),← sub_one_mul,abs_mul] at hx
    have hy := (mul_le_of_le_one_right (abs_nonneg (ρ-1)) (hb.marker.bound i σ)).trans hr
    have hz := pow_le_pow_left₀ (abs_nonneg _)
      (hx.trans (add_le_add (Tag.average_dist P Q i σ) hy)) 2
    rw [sq_abs] at hz
    linarith only [hz,sq_nonneg (P.distance Q 0 σ - M*d)]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hi.const_mul 2).add (integrable_const (2*(M*d)^2))) (.of_forall hh)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul 2) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul]
  linarith only [he,mul_nonneg hm (sq_nonneg d),sq_nonneg d,sq_nonneg (M*d)]

theorem relative_marker (r : Rates ν K A B) (g : Growth ν α C)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (e : Tag.Gain) :
    ∃ t₀ > (0:ℝ), ∀ t ∈ Set.Ioc (0:ℝ) t₀, ∃ δ a₀ M : ℝ, 0 < δ ∧ 0 < a₀ ∧ 0 < M ∧
      ∀ {E : Type} [Fintype E] {l : ℕ} {P Q : Sensor (E × Tag.Bits) 0 l},
        1 ≤ l → Tag.Aligned l P.read → Tag.Aligned l Q.read →
        (∫ σ, |Tag.average P 0 σ - e.val * Real.sin
          (t * Recovery.Layer.Match.magnetic (box l) (Stair.window ν l ψ) 0 σ)| ∂ν.toMeasure) ≤ δ →
        (∫ σ, |Tag.average Q 0 σ - e.val * Real.sin
          (t * Recovery.Layer.Match.magnetic (box l) (Stair.window ν l ψ) 0 σ)| ∂ν.toMeasure) ≤ δ →
        ∀ d ≥ (0:ℝ), (∫ σ, (P.distance Q 0 σ)^2 ∂(freeCube (reference l)).toMeasure) ≤ d^2 →
        ∃ ρ : ℝ, a₀ ≤ ρ ∧ |ρ-1| ≤ M*d ∧
          ∀ i, Residual ν α l (Tag.average P i - ρ • Tag.average Q i) (M*d) := by
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  obtain ⟨U,hU,hu⟩ := Single.prediction_bound g
  obtain ⟨t₀,ht₀,h⟩ := marker_charge r g hu h₀ hn e.pos
  refine ⟨t₀,ht₀,fun t ht => ?_⟩
  obtain ⟨δ,u,hδ,hu',hc⟩ := h t ht
  let M := max (2*(1+U/u)) (U + U/u * U)
  have hm : 2*(1+U/u) ≤ M := le_max_left _ _
  have hv := div_pos hU hu'
  refine ⟨δ,u/U,M,hδ,div_pos hu' hU,lt_of_lt_of_le (by positivity) hm,?_⟩
  intro E _ l P Q hl ha hb hx hy d hd he
  have hr : l ≤ reference l := by unfold reference width; omega
  have hc' := hc l (reference l) hl hr (by unfold reference width; omega)
  obtain ⟨b,hb₀,hb₁⟩ := hc' _ ha.vector ha.marker.bound hx
  obtain ⟨b',hb₀',hb₁'⟩ := hc' _ hb.vector hb.marker.bound hy
  have enlarge {X : Fin 2 → Observable} (h : VectorTest (box l) X) :
      VectorTest (box (reference l)) X := ⟨h.toColors,h.continuous,fun j =>
    (h.support j).mono (Finset.coe_subset.mpr (Cut.box_subset hr))⟩
  obtain ⟨ρ,hρ,hρ',hz⟩ := relative_charge g hH hp hU hu (hl.trans hr)
    (enlarge ha.vector) (enlarge hb.vector) hu' hb₀ hb₀' hb₁ hb₁'
    hd (prediction_difference hl hd ha hb he)
  refine ⟨ρ,hρ,hρ'.trans (mul_le_mul_of_nonneg_right (by linarith only [hv,hm]) hd),fun i => ?_⟩
  have hxy := ha.vector.sub hb.vector ρ
  refine ⟨hxy.continuous i,hxy.support i,?_,fun R hR => ?_⟩
  · exact (residual_square hb he hv.le hρ' i).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hm hd) 2)
  exact (hz R hR i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)
    (Single.price_pos g.free α (hl.trans hr) ((hl.trans hr).trans hR)).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
