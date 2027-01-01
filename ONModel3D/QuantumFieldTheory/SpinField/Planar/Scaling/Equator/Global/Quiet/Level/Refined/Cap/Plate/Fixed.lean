module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Plate.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same constant bounds all half-edge readings on this
fixture, irrespective of how the primitive is fitted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Plate

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Refined.Blend (Growth fee)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x : H} {U : Motion H} {F : H → ℝ} {L : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {S N A B : Finset ι} {f : Finset ι → ℝ} {test : ι → ι → Prop} {C : ℝ}

open Set Metric
variable {W : Set ℂ → VonNeumannAlgebra H} {V E T : Set ℂ} {d κ a : ℝ}
    {D : ι → Set ℂ} {i j : Finset ι} {Z : Finset (Finset ι)}
    {l : Finset (Finset ι) → ℝ}

variable [TopologicalSpace.SeparableSpace H]

theorem fixed (u : Cyclic L Ω) (v : Cyclic L.commutant Ω)
    (hf : U Ω = Ω) (hl : conjugate U L = L) (hm : ∀ E, conjugate U (W E) = W E)
    (g : Read.Dyadic.Detects W Ω) (ht : W T ≤ L)
    (ha : ∀ c ∈ T, W (ball c (2*(a/8))) ≤ L)
    (w : Window.Measurement W x Ω κ a E T D l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y ∈ L.commutant, ‖Y Ω‖ = 1 →
      ∀ f, Window.Measurement W (Y Ω) Ω κ a E T D f →
        |Window.read κ a E D f| ≤ C * ‖Gap.average u v U Y‖ := by
  classical
  let J := {z : Finset (Finset ι) × Finset ι × Finset ι //
    Cut (wide κ a D) (· ⊆ index (envelope κ) D T) z.1 {z.2.1} {z.2.2}}
  have hJ (z : J) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y ∈ L.commutant, ‖Y Ω‖ = 1 →
      ∀ f, Restricted (algebra W (envelope κ) D) (Y Ω) Ω (wide κ a D)
        (index (envelope κ) D T) f →
        |four f z.val.1 {z.val.2.1} {z.val.2.2}| ≤ C * ‖Gap.average u v U Y‖ := by
    obtain ⟨C,hC,hg⟩ := growth w.chart (Circles.ball 0 (Cell.chart_pos w.ratio))
      w.circles w.belt (div_pos w.step (by norm_num)) w.tiles g ha z.property
    refine pair w.tested.base u v hf hl (fun _ => hm _) ?_ z.property ?_ hg hC
    · rwa [w.belt.algebra_eq w.chart]
    exact Finset.disjoint_singleton.mpr
      (z.property.apart _ (Finset.mem_singleton_self _) _ (Finset.mem_singleton_self _)).1
  let C := ∑ z : J, (hJ z).choose
  have hC : 0 ≤ C := Finset.sum_nonneg fun z _ => (hJ z).choose_spec.1
  refine ⟨price (sheets κ a D) * C,mul_nonneg (price_nonneg _) hC,fun Y hy hx f m => ?_⟩
  rw [mul_assoc]
  have hd : Valuation.Separation (wide κ a D) (fun _ _ => False) :=
    ⟨fun h => h.1,fun h => Cell.apart.flip h,fun h => h.elim,fun h => h.elim⟩
  refine edge hd (mul_nonneg hC (norm_nonneg _)) ?_ m.far m.support _
  intro Z i j h
  let z : J := ⟨(Z,i,j),h⟩
  have hz : (hJ z).choose ≤ C := Finset.single_le_sum
    (f := fun z : J => (hJ z).choose) (fun z _ => (hJ z).choose_spec.1) (Finset.mem_univ z)
  exact ((hJ z).choose_spec.2 Y hy hx f m.tested).trans
    (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Plate
end
