module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Lever.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Plan
import Mathlib.Tactic.Positivity

/-! A uniform small-scale threshold independent of the enclosing
algebra. Its radius enters only through the explicit restriction
factor and the condition that each smaller disk fit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever

open Set Metric Filter
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Cap.Filtered (real)
open Cap.Reservoir (Charts)
open Cap.Pass (coefficient)
open Cap.Signal (total)
open Section (charge)
open Refined.Dyadic (step)
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω y : H} {K : Submodule ℂ H} {U : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {M : Set ℂ → VonNeumannAlgebra H}
    {p : ℂ} {q s l A R κ b t : ℝ} {x z : Bool → H} {c : Bool → ℝ}
    {N S T E : Set ℂ} {n : ℕ}
    [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]

local notation "J" => modularConjugation (standard u v)
local notation "C" => Scalar.center Ω U

def Local (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (n : ℕ) (s R A : ℝ) :=
  ∀ N S T, Dyadic.Small n s R N S T →
    ∀ p, (∀ z ∈ N ∪ S ∪ T, dist z p ≤ 40*s) →
      Blend.Growth (M (ball p (100*s))) Ω (M N) (M T) (M S) (Piece.amount A s) 30

omit [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection] in
theorem nonneg (hA : 0 ≤ A) (hl : 0 < l) (hs : 0 < s) (q : ℝ) :
    0 ≤ rate A q l s :=
  mul_nonneg (mul_nonneg zero_le_two (Pass.positive hA _)) (Real.rpow_nonneg (by positivity) _)

theorem uniform (hm : Seamless M) (hd : Read.Dyadic.Detects M Ω) (n : ℕ) (hR : 12 ≤ R) :
    ∃ A ε : ℝ, 0 ≤ A ∧ 0 < ε ∧ ∀ s ∈ Ioo (0:ℝ) ε, Local M Ω n s R A := by
  obtain ⟨A,hA,hg⟩ := Piece.growth hm hd n hR
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  exact ⟨A,ε,hA,hε,fun _ hs => he hs⟩

theorem local_rate (f : Charts M Ω U K q) (hb : conjugate U B = B) (hk : Nest.Reduces u v K)
    (hl : 0 < l) (hi : ∀ p ∈ closure T, M (ball p l) ≤ B) (he : T.Nonempty)
    (hA : 0 ≤ A) (hs : 0 < s) (hs' : 100*s ≤ l) (g : Local M Ω n s R A)
    (h : ∀ N X Y, Section.Cut (Cell.envelope κ) E (2*s) s N X Y → Dyadic.Small n s R N X Y)
    (hy : y ∈ K) (c : Bool → ℝ) (hz : ∀ i, Quarter.Pairs u v (x i) (z i) 1)
    (hx : ∀ i, ‖x i‖ = 1) :
    Signal.Rate c M x Ω (Cell.envelope κ) E T (2*s) s
      (rate A q l s * ‖y‖ + 2 * coefficient A s * ‖Signal.total c z - real J y‖) := by
  intro N X Y hN hT
  have hd := h N X Y hN
  have hm : ∃ p ∈ closure T, ∀ z ∈ N ∪ X ∪ Y, dist z p ≤ 40*s := by
    rcases (N ∪ X ∪ Y).eq_empty_or_nonempty with ha|⟨p,hp⟩
    · exact ⟨_,subset_closure he.choose_spec,by simp [ha]⟩
    exact ⟨p,hT hp,fun z hz => hd.size z hz p hp⟩
  obtain ⟨p,hp,h₁⟩ := hm
  exact bound f hb hk hl (hi p hp) hA hd hs hs' h₁ (g _ _ _ hd p h₁) hy c hz hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever
end
