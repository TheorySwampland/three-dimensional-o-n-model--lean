module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Only the old and the arriving site precisions enter the price.
An arbitrary number of magnetic windows disjoint from the test
cube may remain in the conditioning record. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi boxSum)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord coord_cont observedSites mem_observedSites)
open NonGaussian.Threshold (betaChi_pos)
open Ramp Ramp.Budget.Trial

def Pointwise (ν : Ramp.Channel.State) (p : ℕ) (K : ℝ) : Prop :=
  ∀ {R : ℕ} {Λ U J : Finset Site} {D : Finset White.Tag} {A : Finset Magnetic.Tag}
    {X Z : ℝ} (σ : SpinConfiguration 2) (x : Site) (i : Fin 2),
    let μ := volumeLaw betaChi Λ 0 σ
    ResamplesWindow betaChi U μ → U ⊆ Λ → J ⊆ U →
    (∀ j ∈ D, j.1 ∈ U) → (∀ j ∈ A, j.2.1 ⊆ U) →
    0 < X → Z/X ≤ 1 / boxSum ν R → Limited D (Z+Z) →
    move x (box (R+1)) ⊆ U →
    Disjoint J (move x (box R)) →
    (∀ j ∈ A, Disjoint j.2.1 (move x (box R))) →
    (∫ z, forecast μ X U J D A (coord i x) z ^ (2*p) ∂Magnetic.law μ X A) ≤
      K * (boxSum ν R / ((R:ℝ)+1)^3)^p

theorem pointwise {ν : Ramp.Channel.State} {p : ℕ} (hp : 0 < p) (h : High.Bound ν 1 p) :
    ∃ K, 0 < K ∧ Pointwise ν p K := by
  obtain ⟨K,hK,w⟩ := h
  refine ⟨2^(2*p) * K,by positivity,?_⟩
  intro R Λ U J D A X Z σ x i μ hμ hu hj hd ha hx hz hv hc hs ht
  let S := U \ move x (box R)
  have hS : S ⊆ U := sdiff_subset
  have hJ : J ⊆ S := fun _ hi => mem_sdiff.mpr ⟨hj hi,disjoint_left.mp hs hi⟩
  have hA (j) (hj' : j ∈ A) : j.2.1 ⊆ S :=
    fun _ hi => mem_sdiff.mpr ⟨ha j hj' hi,disjoint_left.mp (ht j hj') hi⟩
  have h₀ : x ∈ U := hc (in_cube.mpr (by rw [dist_self]; positivity))
  let x' : ↥Λ := ⟨x,hu h₀⟩
  have hD (j) (hj' : j ∈ D) := hu (hd j hj')
  let B := table D X hD
  let T := observedSites Λ S
  have hh (y : ↥Λ) (hy : y ∈ T) : y.val ∉ move x'.val (box R) :=
    (mem_sdiff.mp ((mem_observedSites ..).mp hy : y.val ∈ S)).2
  have hprice (z) : B.price z ≤ 4*1 / boxSum ν R := by
    refine (table_price hD hx hv z).trans ?_
    rw [add_div,mul_div_assoc]
    linarith only [hz]
  have he : Even (2*p) := ⟨p,two_mul p⟩
  have hb := B.estimate_bound (freeGraph betaChi_pos.le Λ) T he (coord_cont i x')
    (Bridge.Channel.coord_bound i x') (fun ξ => w B T ξ (x := x') (hc.trans hu) hh
      (fun _ => Real.sqrt_nonneg _) hprice i)
  rw [mul_assoc]
  exact (matched (Layout.of_table D X hD) σ i x' he (by positivity)
    hμ hS (hS.trans hu) hJ hd hA h₀).trans (mul_le_mul_of_nonneg_left hb (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
