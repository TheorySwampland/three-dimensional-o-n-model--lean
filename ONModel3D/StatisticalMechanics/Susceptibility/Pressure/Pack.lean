module

public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Field
public import ONModel3D.StatisticalMechanics.Susceptibility.Chess.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Disjoint.Result

/-! Multiply the disjoint conditional gains and average all their readings in zero field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Pressure

open MeasureTheory Filter PhaseDiagram
open FixedCenter.Large (prismMap twist uniform action)
open FixedCenter.Large.Charge (plane layerKernel level cycle sectionLevel)
open Stiffness.Slab (Plate fieldPotential)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {M n : ℕ}

open FixedCenter.Large
open Stiffness.Slab (act act_eq_energy)
open LeeYang (prior projection)
variable {k r : ℕ}

theorem cube_pack (hβ : 0 ≤ β) (hij : i ≠ j) (hh : 0 < h) (t : ℝ)
    (hr : r ≤ k) (P : Board.Piece k (2^r)) (hi : Board.Inside P)
    {b : ℝ} (hb : 0 ≤ b) (he : b ≤ Board.average β i j P) :
    (h^2/4 * Real.exp (|t| * (2:ℝ)^r) * b) ^ ((2^(k-r):ℕ)^3) *
      Real.exp (-(2*h*Fintype.card (DyadicTorus k))) ≤
      Real.exp ((Fintype.card (DyadicTorus k) : ℝ) * cubeGain β i j h t k) := by
  obtain ⟨F,hd,hF⟩ := Chess.fill hβ hij hr P hi
  let V : ℝ := Fintype.card (DyadicTorus k)
  let M := (2^(k-r):ℕ)^3
  let u := h^2/4 * Real.exp (|t| * (2:ℝ)^r)
  let Z (σ : DyadicTorus k → Spin N) := ∏ x, Board.value β i j (F x) σ
  have hz : Continuous Z := continuous_finsetProd _ fun x _ => Board.continuous_value _ _ _ _
  have hc : Continuous fun σ => (u ^ M * Real.exp (-(h*V))) * Z σ := continuous_const.mul hz
  have hl (σ) : u ^ M * Real.exp (-(h*V)) * Z σ ≤ ratio β i j h t k σ := by
    have hx := Disjoint.lower F hd (by positivity) hij (fun _ => hβ) hh t σ
    rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hx
    exact hx
  have ht := cube_lower hβ hij hh.le t hc hl
  rw [integral_const_mul] at ht
  refine le_trans ?_ ht
  have hw := (pow_le_pow_left₀ hb he M).trans hF
  have hpos : 0 ≤ Real.exp (-(h*V)) * (u ^ M * Real.exp (-(h*V))) := by
    unfold u
    positivity
  have hw' := mul_le_mul_of_nonneg_left hw hpos
  rw [mul_assoc (Real.exp _),mul_assoc (Real.exp _)] at hw'
  refine le_trans (le_of_eq ?_) hw'
  change (u*b)^M * Real.exp (-(2*h*V)) = _
  rw [show -(2*h*V) = -(h*V) + -(h*V) by ring, Real.exp_add,mul_pow]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Pressure
end
