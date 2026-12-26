module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Translate.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Summable

/-! Four separated pairs of centers control the overlap of the two
bridge majorants. The bound is uniform in the finite volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

theorem apart {p : ℝ} (hp : 3/2 < p) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ a b c d : Site,
      L ≤ ‖a-c‖ → L ≤ ‖a-d‖ → L ≤ ‖b-c‖ → L ≤ ‖b-d‖ →
      ∀ Λ : Finset Site, ∑ x ∈ Λ, cloud p a b x * cloud p c d x ≤ ε := by
  obtain ⟨L,hL,ht⟩ := translate (fun x => (decay_pos p x).le) (square hp)
    (half_pos (half_pos he))
  refine ⟨L,hL,fun a b c d hac had hbc hbd Λ => ?_⟩
  simp only [cloud, add_mul, mul_add, Finset.sum_add_distrib]
  exact (add_le_add (add_le_add (ht a c hac Λ) (ht b c hbc Λ))
    (add_le_add (ht a d had Λ) (ht b d hbd Λ))).trans_eq (by rw [add_halves,add_halves])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor
