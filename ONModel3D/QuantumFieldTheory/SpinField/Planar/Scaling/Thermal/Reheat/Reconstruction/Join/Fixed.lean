module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join.Definition

/-! A single order of the raw ratio check controls every orientation
at that order. In the reverse direction it gives the ratio inequality
eventually on every realization of the same law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open FirstZero.Ball (Away)
open Length (Band)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {n m : ℕ} {Δ : ℝ} {X : Config 2 n} {V : Set (Point 2)}

private theorem compare_ratio {Y : Config 2 (m+m)} (hi : Function.Injective Y) (ha : Away Y) :
    value P Y / pairProduct Δ Y ≤ value P (positions Y) / pairProduct Δ (positions Y) ↔
    value P Y ≤ FirstZero.Ball.weight (-Δ) Y * value P (positions Y) := by
  have hp : FirstZero.Ball.weight (-Δ) Y * pairProduct Δ (positions Y) = pairProduct Δ Y := by
    rw [pairProduct_inverted Δ ha, ← mul_assoc, FirstZero.Ball.weight_cancel Δ ha, one_mul]
  have hw : FirstZero.Ball.weight (-Δ) Y ≠ 0 :=
    left_ne_zero_of_mul (hp.trans_ne (pairProduct_pos Δ hi).ne')
  rw [← mul_div_mul_left (value P (positions Y)) _ hw, hp,
    div_le_div_iff_of_pos_right (pairProduct_pos Δ hi)]

private theorem zero (h : Realization S b a z P) (hS : IsRawField S)
    {s : Fin n → Bool} (hs : ¬ Balanced s) (hi : Function.Injective X) :
    reading P s X = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (h.signed_limit hS s hi)
    tendsto_const_nhds (Eventually.of_forall fun j => ?_)
  rw [signed,unbalanced (Length.Return.Active.band (b j)) hs,mul_zero]

theorem Bound.of_ratios (h : Realization S b a z P) (hS : IsRawField S) (hs : Scales P Δ)
    (hz : 0 ∉ V)
    (hr : ∀ Y : Config 2 (m+m), Function.Injective Y →
      (∀ i, Y i ∈ V) → ∀ ε > (0 : ℝ), ∃ (b : ℕ → Band) (a z : ℕ → Spacing),
        Realization S b a z P ∧ ∃ᶠ j in atTop, favorable Y ε (b j) (a j)) :
    Bound P Δ V (m+m) := by
  intro s X hi hx
  by_cases hbal : Balanced s
  · obtain ⟨k,e,he⟩ := hbal.arrange
    have hm : k = m := by
      have hkm : k+k = m+m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
      omega
    subst k
    let Y := X ∘ e
    have hj : Function.Injective Y := hi.comp e.injective
    have hv : ∀ i, Y i ∈ V := fun i => hx (e i)
    have hp : value P Y ≤ FirstZero.Ball.weight (-Δ) Y * value P (positions Y) := by
      apply (compare_ratio hj (fun i h' => hz (h' ▸ hv i))).mp
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨_,_,_,h',hf⟩ := hr Y hj hv ε hε
      exact le_of_tendsto_of_tendsto_of_frequently (quotient_limit h' hS hs hj)
        ((quotient_limit h' hS hs (inverted hj)).add_const ε) hf
    have ht := (h.signed_limit hS s hi).sub
      ((h.signed_limit hS s (inverted hi)).const_mul (FirstZero.Ball.weight (-Δ) X))
    have hu := (h.signed_limit hS (ends m) hj).sub
      ((h.signed_limit hS (ends m) (inverted hj)).const_mul (FirstZero.Ball.weight (-Δ) Y))
    have hlim : reading P s X - FirstZero.Ball.weight (-Δ) X * reading P s (positions X) =
        value P Y - FirstZero.Ball.weight (-Δ) Y * value P (positions Y) :=
      tendsto_nhds_unique_of_eventuallyEq ht hu (Eventually.of_forall fun j =>
        (congrFun (difference_reindex e he b a z Δ X) j).symm)
    exact sub_nonpos.mp (hlim.trans_le (sub_nonpos.mpr hp))
  · rw [zero h hS hbal hi,zero h hS hbal (inverted hi),mul_zero]

theorem Bound.eventually (he : Bound P Δ V (m+m)) (h : Realization S b a z P)
    (hS : IsRawField S) (hs : Scales P Δ) (hz : 0 ∉ V)
    {Y : Config 2 (m+m)} (hi : Function.Injective Y) (hy : ∀ i, Y i ∈ V)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, favorable Y ε (b j) (a j) := by
  have hp := (compare_ratio (Δ := Δ) (P := P) hi (fun i h' => hz (h' ▸ hy i))).mpr
    (he (ends m) Y hi hy)
  have ht := (quotient_limit h hS hs hi).eventually_lt
    ((quotient_limit h hS hs (inverted hi)).add_const ε)
    (hp.trans_lt (lt_add_of_pos_right _ hε))
  exact ht.mono fun _ h' => h'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join
