module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.PairProduct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Inversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Inversion

/-! One raw lattice ratio per order tests inversion. The numerator is a
balanced configuration of unit charges. The denominator pairs its
first and second halves, using each actual two-point reading at the
same lattice spacing and temperature as the numerator. The test
contains neither a scaling dimension nor a field normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open FirstZero.Ball (Away)
open Heat.Sign (coefficient)
open Length (Band)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {m : ℕ} {Δ : ℝ} {X : Config 2 (m + m)} {V : Set (Point 2)}

namespace Reconstruction

def quotient (β : ℝ) (A : Spacing) (X : Config 2 (m + m)) : ℝ :=
  cellCharge β A (ends m) X / latticeProduct β A X

def favorable (X : Config 2 (m + m)) (ε β : ℝ) (A : Spacing) : Prop :=
  quotient β A X ≤ quotient β A (positions X) + ε

def RatioTest (S : LatticeFamily) (P : FieldLaw 2) (V : Set (Point 2)) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ X : Config 2 (m+m), Function.Injective X →
    (∀ i, X i ∈ V) → ∀ ε > (0 : ℝ), ∃ (b : ℕ → Band) (a z : ℕ → Spacing),
      Realization S b a z P ∧ ∃ᶠ j in atTop, favorable X ε (b j) (a j)

def value (P : FieldLaw 2) (X : Config 2 (m + m)) : ℝ :=
  ∑ l : Fin (m+m) → Fin 2, coefficient (ends m) l * Equator.Magnetic.kernel P (m+m) l X

theorem quotient_limit (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (hi : Function.Injective X) :
    Tendsto (fun j => quotient (b j) (a j) X) atTop (𝓝 (value P X / pairProduct Δ X)) := by
  refine ((h.signed_limit hS (ends m) hi).div (product_limit h hS hs hi)
    (pairProduct_pos Δ hi).ne').congr fun j => ?_
  exact mul_div_mul_left _ _ (pow_ne_zero _ (z j).property.ne')

theorem RatioTest.bound (he : RatioTest S P V) (hS : IsRawField S) (hs : Scales P Δ)
    (hm : 2 ≤ m) (hi : Function.Injective X) (hx : ∀ i, X i ∈ V) :
    value P X / pairProduct Δ X ≤ value P (positions X) / pairProduct Δ (positions X) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨b,a,z,h,hf⟩ := he m hm X hi hx ε hε
  exact le_of_tendsto_of_tendsto_of_frequently (quotient_limit h hS hs hi)
    ((quotient_limit h hS hs (inverted hi)).add_const ε) hf

theorem RatioTest.pull (he : RatioTest S P V) (hS : IsRawField S) (hs : Scales P Δ)
    (hz : 0 ∉ V) (hm : 2 ≤ m) (hi : Function.Injective X) (hx : ∀ i, X i ∈ V) :
    value P X ≤ FirstZero.Ball.weight (-Δ) X * value P (positions X) := by
  have ha : Away X := fun i h => hz (h ▸ hx i)
  have hp : FirstZero.Ball.weight (-Δ) X * pairProduct Δ (positions X) = pairProduct Δ X := by
    rw [pairProduct_inverted Δ ha, ← mul_assoc, FirstZero.Ball.weight_cancel Δ ha, one_mul]
  have hw : FirstZero.Ball.weight (-Δ) X ≠ 0 :=
    left_ne_zero_of_mul (hp.trans_ne (pairProduct_pos Δ hi).ne')
  have hb := he.bound hS hs hm hi hx
  rw [← mul_div_mul_left (value P (positions X)) _ hw, hp] at hb
  exact (div_le_div_iff_of_pos_right (pairProduct_pos Δ hi)).mp hb

theorem RatioTest.comparison (he : RatioTest S P V) (h : Realization S b a z P)
    (hS : IsRawField S) (hs : Scales P Δ) (hz : 0 ∉ V) :
    Comparison b a z Δ V := by
  intro n hn s hs' Y hi hx
  obtain ⟨m,e,he'⟩ := hs'.arrange
  have hm : 2 ≤ m := by
    have hmn : m + m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
    omega
  have hj := hi.comp e.injective
  have hp := he.pull hS hs hz hm hj (fun i => hx (e i))
  have hu := (h.signed_limit hS (ends m) hj).sub
    ((h.signed_limit hS (ends m) (inverted hj)).const_mul (FirstZero.Ball.weight (-Δ) (Y ∘ e)))
  have ht := hu.max (tendsto_const_nhds (x := (0 : ℝ)))
  rw [← difference_reindex e he']
  unfold value at hp
  rw [max_eq_right (sub_nonpos.mpr hp)] at ht
  exact ht

end Reconstruction

theorem Realization.conformal_of_ratios (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (ho : IsOpen V) (hne : V.Nonempty) (hz : 0 ∉ V)
    (hv : Set.MapsTo UniqueCFT.Kelvin.inv V V) (he : Reconstruction.RatioTest S P V) :
    Conformal (componentKernel P) Δ :=
  h.conformal_of_charges hS hs ho hne hz hv (he.comparison h hS hs hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
