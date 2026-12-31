module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Quadrature
public import Mathlib.Tactic.Ring

/-! Compare a local insertion with its point density using one residual bound for both the lattice error and the modulus of continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Local.Grid (selected tile point cover step)
open scoped Topology Classical symmDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point 2)} {a b C : ℝ}


open Local.Grid
variable {Z : Type} [NormedAddCommGroup Z] {p L : ℕ} {γ : ℝ}

def loss (b : ℝ) (p L : ℕ) (R : ℕ → Z) (n : ℕ) := (b^n)^3 * ‖R (p*(n-L))‖

theorem summable_loss (hb : 1 < b) (hg : 0 < γ) (hp : b^3 < γ^p)
    {R : ℕ → Z} (hr : ∀ j, ‖R j‖ ≤ C * (γ⁻¹)^j) (L : ℕ) :
    Summable (loss b p L R) := by
  have h₀ := zero_lt_one.trans hb
  have hlt : b^3 * (γ⁻¹)^p < 1 := by rwa [inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)]
  have hs := summable_geometric_of_lt_one (by positivity) hlt
  refine (summable_nat_add_iff L).mp ((hs.mul_left ((b^L)^3 * C)).of_norm_bounded fun n => ?_)
  rw [loss,Nat.add_sub_cancel,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hr _) (by positivity)).trans_eq ?_
  rw [pow_add,mul_pow,pow_mul,mul_pow,← pow_mul,← pow_mul (b:ℝ) 3 n,Nat.mul_comm n 3]
  ring

variable [CompleteSpace E]

theorem comparison (P : I → E →L[ℝ] ℝ)
    (h : Regular S) (hb : 1 < b) (hg : 0 < γ) (hp : b^3 < γ^p)
    {R : ℕ → Z} (hr : ∀ j, ‖R j‖ ≤ C * (γ⁻¹)^j)
    (L : ℕ) (f : Point 2 → E) (g : ℕ → Site → E) (t : E)
    {C₀ C₁ C₂ : ℝ} (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂)
    (hf : ∀ y ∈ S, ‖f y‖ ≤ C₀)
    (ho : ∀ n : ℕ, ∀ y ∈ S, ∀ z ∈ S, ‖y-z‖ ≤ (b^(n+L))⁻¹ →
      ((b^(n+L))⁻¹)^3 * ‖view P (f y - f z)‖ ≤ C₁ * ‖R (p*n)‖)
    (hi : ∀ n : ℕ, ∀ i ∈ selected ((b^(n+L))⁻¹) S,
      ‖view P (g (n+L) i - (((b^(n+L))⁻¹)^3) • f (point ((b^(n+L))⁻¹) i))‖ ≤ C₂ * ‖R (p*n)‖)
    (ht : ∀ i, P i t = ∫ x in S, P i (f x)) :
    Small (unseen P) (fun n => (∑ i ∈ selected ((b^n)⁻¹) S, g n i) - t) := by
  have hs := summable_loss hb hg hp hr L
  have h₀ := zero_lt_one.trans hb
  have hl (n) : 0 ≤ loss b p L R n := by unfold loss; positivity
  have he (D : ℝ) (n : ℕ) : ((b^(n+L))⁻¹)^3 * (D * loss b p L R (n+L)) = D * ‖R (p*n)‖ := by
    rw [loss,Nat.add_sub_cancel,inv_pow,mul_left_comm,inv_mul_cancel_left₀ (by positivity)]
  refine weak_quadrature P h hb hf (hs.mul_left C₁) (fun n => mul_nonneg hc₁ (hl n)) ?_
    (hs.mul_left C₂) (fun n => mul_nonneg hc₂ (hl n)) g ?_ t ht
  · filter_upwards [eventually_ge_atTop L] with m hm
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm L n]
    intro y hy z hz hdist
    exact (mul_le_mul_iff_right₀ (show 0 < ((b^(n+L))⁻¹)^3 by positivity)).mp
      ((ho n y hy z hz hdist).trans_eq (he C₁ n).symm)
  · filter_upwards [eventually_ge_atTop L] with m hm
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm L n]
    exact fun i hi' => (hi n i hi').trans_eq (he C₂ n).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
