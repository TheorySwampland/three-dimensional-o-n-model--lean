module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Recurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the interpolated loss to a single small angle of the continuous reference vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate

open Critical Filter MeasureTheory Real
open Recovery.Plane (space project vacuum)
open UniqueCFT.Modular
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H}
    {c a : ℝ} {X : Field 2 → ℝ}

variable {Ω : H} {U : ℝ → H →ₗᵢ[ℂ] H} {ζ : ℝ → H} {B r : ℝ} {m k : ℕ}

theorem middle (hc : Cyclic M.commutant Ω) (hj : j (vacuum Q) = Ω)
    (hm : 0 < m) (hk : 0 < k) (hr : 0 < r) (hB : 0 ≤ B)
    (h : Chain M j U ζ B c (m*r) (m*k)) :
    ‖ζ (π/m)‖ ≤ B*(exp (π*(1+π)*r) - 1) +
      exp (2*(π*(1+π)*r) + B + ‖ζ 0‖ + π^2*r - c*r^2*m) := by
  obtain ⟨V,η,hV,hΔ,h₀,hR,hN,hζ⟩ := h
  let δ := π / (↑(m*k):ℝ)
  let D := π*(1+π)*r
  let A := D + (B + ‖ζ 0‖)
  have hd : 0 < δ := by unfold δ; positivity
  let f := fun i => if hi : i ≤ m*k then ‖weight (hV i hi) hd.le (η i)‖ else 0
  have hf (i : ℕ) : 0 ≤ f i := by unfold f; split <;> positivity
  have hp (i) (hi : i ≤ m*k) : f i ≤ exp D * ‖η i‖ := by
    unfold f
    rw [dite_eq_left hi]
    exact (weight_bound (hV i hi) hd.le (η i)).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (initial_cost hm hk hr)) (norm_nonneg _))
  have hz : f 0 ≤ exp A := by
    unfold A
    rw [exp_add]
    refine (hp _ (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    rw [h₀]
    exact (le_add_of_nonneg_left hB).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hn : f (m*k) ≤ exp (A-c*(m*r)^2) := by
    refine (hp _ le_rfl).trans (mul_le_mul_of_nonneg_left hN (exp_pos _).le |>.trans ?_)
    rw [← mul_assoc,sub_eq_add_neg,exp_add A,neg_mul]
    unfold A
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (norm_nonneg _)).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) (exp_pos _).le)
      (exp_pos _).le
  have ht (i : ℕ) (hi : i+2 ≤ m*k) :
      f (i+1)^2 ≤ exp (2*(δ^2*(m*r)/2)) * f i * f (i+2) := by
    have hi' : i < m*k := by omega
    have hi'' : i+1 < m*k := hi
    simp only [f,dite_eq_left hi,dite_eq_left hi'.le,dite_eq_left hi''.le]
    exact recurrence hc hj (hV i hi'.le) (hV _ hi''.le) (hV _ hi)
      (hΔ i hi') (hΔ _ hi'') hd (hR i hi') (hR _ hi'')
  have hmid := intermediate hm hk hr hf hz hn ht
  have hkm := Nat.le_mul_of_pos_left k hm
  have hη : ‖η k‖ ≤ exp D * f k := by
    unfold f
    rw [dite_eq_left hkm]
    exact (undo hc hj (hV k hkm) hd.le _).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (initial_cost hm hk hr)) (norm_nonneg _))
  have hv := hζ k hk hkm
  rw [grid_cost hm hk,grid_angle hm hk,← dist_eq_norm,dist_comm,dist_eq_norm] at hv
  refine (norm_le_norm_sub_add (ζ (π/m)) (η k)).trans (add_le_add hv ?_)
  refine hη.trans ((mul_le_mul_of_nonneg_left hmid (exp_pos _).le).trans_eq ?_)
  rw [← exp_add]
  congr 1
  unfold A D
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate
end
