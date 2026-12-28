module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Cell

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Small

open Wick WardFlux


/-! Summing over the distinguished leg makes the magnetic estimate independent
of the stress center. The square and one inverse distance are still locally
integrable, with sharp scaling for two shrinking balls. -/

open Finset

variable {n : ℕ} {i j : Fin n} {L : Fin n → Set (Point 2)} {Δ : ℝ}

def envelope (Δ : ℝ) (i : Fin n) (y : Config 2 n) : ℝ :=
  ∑ a, magneticWeight Δ (order i a) y

theorem envelope_nonneg (Δ : ℝ) (i : Fin n) (y : Config 2 n) : 0 ≤ envelope Δ i y :=
  sum_nonneg fun _ _ => magneticWeight_nonneg _ _ _

theorem weight_le_envelope (Δ : ℝ) (i a : Fin n) (y : Config 2 n) :
    magneticWeight Δ (order i a) y ≤ envelope Δ i y :=
  single_le_sum (f := fun k => magneticWeight Δ (order i k) y)
    (fun _ _ => magneticWeight_nonneg _ _ _) (mem_univ a)

theorem envelope_edge (i : Fin n) (y : Config 2 n) {a b : Fin n} (h : a ≠ b) :
    (radius (y a - y b))⁻¹ ≤ Real.sqrt (envelope 1 i y) :=
  (edge_root (order i a) y h).trans (Real.sqrt_le_sqrt (weight_le_envelope 1 i a y))

def sqConst (n : ℕ) : ℝ := (n:ℝ) * (2*(n:ℝ)+2)^n

theorem sqConst_nonneg (n : ℕ) : 0 ≤ sqConst n := by unfold sqConst; positivity

theorem envelope_sq (Δ : ℝ) (i : Fin n) (y : Config 2 n) :
    envelope Δ i y ^ 2 ≤ sqConst n * envelope (2*Δ) i y := by
  have hs := sq_sum_le_card_mul_sum_sq (s := univ)
    (f := fun a => magneticWeight Δ (order i a) y)
  rw [card_univ, Fintype.card_fin] at hs
  refine hs.trans ?_
  rw [sqConst, mul_assoc, envelope]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  rw [Finset.mul_sum]
  exact sum_le_sum fun _ _ => magnetic_square _ _ _

theorem envelope_box (hΔ : 0 < Δ) (hu : Δ < 3/2)
    (hL : ∀ k, volume (L k) ≠ ⊤) (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → 4*d ≤ 1 → ∀ x : Point 2,
      IntegrableOn (envelope Δ i) (box L i j x d) ∧
      (∫ y in box L i j x d, envelope Δ i y) ≤ C * d^(6-2*Δ) := by
  obtain ⟨C,hC,hb⟩ := magnetic_box hΔ hu hL hij
  have hn : 0 < n := i.pos
  refine ⟨n*C, by positivity, fun d hd hd' x => ?_⟩
  have he (a : Fin n) := hb d hd hd' x _ (order_last i a)
  have hi (a : Fin n) (_ha : a ∈ univ) := (he a).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold envelope
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum fun a _ => (he a).2).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
