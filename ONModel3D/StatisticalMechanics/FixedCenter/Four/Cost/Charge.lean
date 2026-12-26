module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Invoice
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Result

/-! Apply one uniform coefficient to all sampled pairs. The diagonal
uses the constant function and the other entries use the full kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

variable {c d : Fin N} {H : Space N T → ℝ} {β h s t L p M C : ℝ}

open LayerBridge.Capacity (mean_const_mul)
open Variance (chance)

variable {hab : a ≠ b}

def coefficient : ℝ := Classical.choose Price.bound

theorem coefficient_pos : 0 < coefficient := (Classical.choose_spec Price.bound).1

theorem invoice (g : Model hab H h) (e : Input hab H c d h t C)
    (hca : c ≠ a) (hcb : c ≠ b) (hp : 0 < p) (hp₁ : p ≤ 1/2)
    (hh : 0 < h) (he : h = p*t) (hL : 8 ≤ L) :
    Invoice hab H c d h t L p coefficient := by
  let := Record.law_probability g.cont
  constructor
  · intro i
    have one : Price.Refines (Record.law H) (signal c) (fun _ => 1) (fun _ _ => 1) :=
      ⟨fun _ => continuous_const, fun _ _ => zero_le_one, fun _ _ => rfl⟩
    have r := (Classical.choose_spec Price.bound).2 hp hp₁ hh he hL
      (e.diag i) (g.refines_harmonic hca hcb i) (g.refines_mag hca hcb i) one i i
    simp only [forced, payment, ite_true, diagonal, chance, Record.mean_eq_integral]
    simp only [integral_const, probReal_univ, one_smul, mul_one] at r
    exact r
  · intro i j hij
    simp only [forced, payment, ite_eq_right hij, joint, base, chance, Record.mean_eq_integral]
    exact (Classical.choose_spec Price.bound).2 hp hp₁ hh he hL
      (e.pair i j hij) (g.refines_plane hca hcb i j) (g.refines_triple hca hcb i j)
        (g.refines_kernel hca hcb i j) i j

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
