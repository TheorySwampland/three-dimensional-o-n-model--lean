module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Assembly
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Boxes

/-! The joint angular comparison for two and three periodic rows in the
form needed by the reverse entropy argument, os/vector/bridge.md, lines 21–61. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram LayerChain Prism
variable {T K : Type} [AddCommGroup T] [DecidableEq T] [Fintype K]
    {p : Site →+ T} {k : Fin 3} {L w u v : ℕ} {t : K → ℤ}
open Twist (graphWeight)
variable {β : ℝ} {ρ : T → ℝ}
open Twist (average connected conditional)
variable [Fintype T]
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Charge (Disc joined joinSpin)
open Activation (Record pr)
open Separation (AngleLaw freeAngles wiredAngles rowLaw rowTest)
variable {N : ℕ+} {i j : Fin N} {E : ℝ}
open Separation (PairUpper TripleLower)

variable {a b c : ℤ}

theorem pair_upper (hij : i ≠ j) (hβ : 0 ≤ β)
    (H : Chart p k L w ![a,c]) (hp : Projects i j β p k L w ![a,c] E) :
    PairUpper k (face k L) a c (torusState N β p)
      ((freeAngles i j β (slab k L 0 (w+1))).update hij (torusState N β p))
      (error β k L w + E) := by
  apply PairUpper.of_products
  intro f g hf hg
  have hn : ∀ d, ∀ x, 0 ≤ ![f,g] d x := by
    intro d
    fin_cases d
    · exact hf
    · exact hg
  have hu := H.compare_free (by decide) hij hβ ![f,g] hn hp
  simp only [Fin.prod_univ_two] at hu
  exact hu

theorem triple_lower (hij : i ≠ j) (hβ : 0 ≤ β)
    (H : Chart p k L w ![a,b,c]) (hp : Projects i j β p k L w ![a,b,c] E) :
    TripleLower k (face k L) a b c (torusState N β p)
      ((wiredAngles hij β (slab k L 0 w)).update hij (torusState N β p))
      (error β k L w + error β k L w + E) := by
  apply TripleLower.of_products
  intro f g h hf hg hh
  have hn : ∀ d, ∀ x, 0 ≤ ![f,g,h] d x := by
    intro d
    fin_cases d
    · exact hf
    · exact hg
    · exact hh
  have hl := H.compare_wired (by decide) hij hβ ![f,g,h] hn hp
  simp only [Fin.prod_univ_three] at hl
  exact hl

theorem pair_upper_mono {μ ν : ProbabilityMeasure (SpinConfiguration N)} {B : Finset Site}
    (h : PairUpper k B a c μ ν E) {E' : ℝ} (he : E ≤ E') : PairUpper k B a c μ ν E' :=
  fun F hf => (h F hf).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
    (integral_nonneg hf))

theorem triple_lower_mono {μ ν : ProbabilityMeasure (SpinConfiguration N)} {B : Finset Site}
    (h : TripleLower k B a b c μ ν E) {E' : ℝ} (he : E ≤ E') : TripleLower k B a b c μ ν E' :=
  fun F hf => (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg he))
    (integral_nonneg hf)).trans (h F hf)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
