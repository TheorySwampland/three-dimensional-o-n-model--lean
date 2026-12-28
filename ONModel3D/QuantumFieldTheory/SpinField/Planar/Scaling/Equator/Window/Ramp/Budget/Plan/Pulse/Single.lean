module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Coverage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # One increment of the magnetic plan

Write the uniform average over a trial window as a site sum over the
whole region. The cost at a site depends on the old record only. All
candidate blocks together retain an inverse square in the outer ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Budget.Trial

open Magnetic
open Scale (windowMass)
open Budget.Geometry (location)

variable {ν μ : Channel.State} {R : ℕ} {N : ℝ} {U V J P : Finset Site}
  {D : Finset White.Tag} {A : Finset Tag} {c o : Site} {l : ℕ}

theorem weighted_sum (F : Site → ℝ) (b : ℝ) (h : Relay.offset o l ⊆ V) :
    6 * b^2 * (∑ x ∈ Relay.offset o l, F x / ((Relay.offset o l).card:ℝ)) =
      b^2 * ∑ x ∈ V, (6 * F x) * windowMass o l x := by
  have ht : (∑ x ∈ Relay.offset o l, (6 * F x) * windowMass o l x) =
      ∑ x ∈ V, (6 * F x) * windowMass o l x := by
    refine Finset.sum_subset h fun i _ hi => ?_
    simp [windowMass,hi]
  rw [← ht, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [windowMass,ite_eq_left hx,div_eq_mul_inv]
  ring

def price (μ : Channel.State) (X : ℝ) (U J P : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (x : Site) :=
  6 * ∑ i : Fin 2, ∫ p,
    ((∫ σ, Channel.signal x σ i ∂(state μ X U (J ∪ P) D A p).toMeasure) -
      ∫ σ, Channel.signal x σ i ∂(state μ X U J D A p).toMeasure)^2 ∂Magnetic.law μ X A

theorem price_nonneg (μ : Channel.State) (X : ℝ) (U J P : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (x : Site) :
    0 ≤ price μ X U J P D A x := mul_nonneg (by norm_num)
  (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

theorem single (t : Grid ν R N) (W : Finset Site) (ω : t.Ω W) (b : ↥(t.B W))
    {i : ℕ} (hi : i < t.f) (hμ : ResamplesWindow betaChi U μ) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (hd : ∀ d ∈ D, d.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hv : V ⊆ U)
    (hs : (t.tag W ω b i).2.1 ⊆ V) (hn : t.tag W ω b i ∉ A)
    (hm : ∀ j : Tag, j.2.1 ⊆ V → ∀ k, error μ j k ≤ error ν j k) :
    UniqueCFT.Entropy.cmi (H μ X) (old (truth P)) (old (White.labels J D))
        (fresh (insert (t.tag W ω b i) A)) ≤
      UniqueCFT.Entropy.cmi (H μ X) (old (truth P)) (old (White.labels J D)) (fresh A) +
        allowance t.C (order t.σ) / N^4 + (t.tag W ω b i).2.2^2 *
          ∑ x ∈ V, price μ X U J P D A x * windowMass (location t.r ω b) (t.length i) x := by
  rw [show insert (t.tag W ω b i) A = A ∪ {t.tag W ω b i} by simp, fresh_union,
    UniqueCFT.Entropy.cmi_chain,add_assoc]
  apply add_le_add_right
  refine (cmi hμ X hp hj hd ha (hs.trans hv) hn (order t.σ)).trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left (hm _ hs _) (by norm_num)).trans (trial t W ω b hi)
  exact (weighted_sum (fun x => ∑ i : Fin 2, ∫ p,
    ((∫ σ, Channel.signal x σ i ∂(state μ X U (J ∪ P) D A p).toMeasure) -
      ∫ σ, Channel.signal x σ i ∂(state μ X U J D A p).toMeasure)^2 ∂Magnetic.law μ X A)
    (t.tag W ω b i).2.2 (o := location t.r ω b) (l := t.length i) hs).le

theorem total (t : Grid ν R N) (hu : U ⊆ move c (box (2*R))) :
    ((t.B U).card:ℝ) * (allowance t.C (order t.σ) / N^4) ≤
      343 * allowance t.C (order t.σ) / N^2 := by
  have hn := t.resolution.pos
  have hc := allowance_nonneg t.resolution.growth.constant_pos.le (order t.σ)
  have hd : N^t.δ ≤ N^2 := by
    rw [← Real.rpow_natCast,Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le t.size.one (by linarith [t.size.upper])
  have hb : ((t.B U).card:ℝ) ≤ 343 * N^2 :=
    (t.size.candidates hu).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ allowance t.C (order t.σ) / N^4)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse
end
