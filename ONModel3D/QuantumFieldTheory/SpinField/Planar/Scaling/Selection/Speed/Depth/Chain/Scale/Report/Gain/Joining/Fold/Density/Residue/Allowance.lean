module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One exponential precision absorbs the number of modified legs, the two physical reference factors and the entire unchanged word. The choice is independent of the eventual depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

open Finset Filter Real WordJet PowerSeries Reference
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open UniqueCFT.Report (Law)
open Profile (Panel base unitSeries)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X]
    (T : Panel A) (q : Law (↥T.sites → A))
    (g : T.Test → X → Direction) (x : X) (h : T.Test →ₗ[ℝ] Direction)
    {Z B M H D E η : ℝ} {k r j d : ℕ}

theorem price (hB : 1 ≤ B) (Z : ℝ) (k : ℕ) (γ : ℝ) (M : ℕ) :
    ∃ n : ℕ, ∀ j : ℕ, 1 ≤ j →
      (1+3*(j:ℝ))*(fee k*(exp (-(n:ℝ)*j)*(Z^2*
        (exp (j:ℝ)*(4*exp (γ*j)^2*B^(j+1)))))) ≤ exp (-(M:ℝ)*j) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (3+fee k+4*Z^2+1+2*γ+2*B+M)
  refine ⟨n,fun j hj => ?_⟩
  have hj₀ : 1 ≤ (j:ℝ) := Nat.one_le_cast.mpr hj
  have h₀ (a : ℝ) (ha : 0 ≤ a) : a ≤ exp (a*j) :=
    (le_mul_of_one_le_right ha hj₀).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have h₁ : 1+3*(j:ℝ) ≤ exp (3*j) := by rw [add_comm]; exact Real.add_one_le_exp _
  have h₂ := h₀ _ (fee_nonneg k)
  have h₃ := h₀ _ (by positivity : 0 ≤ 4*Z^2)
  have hb := zero_le_one.trans hB
  have h₄ : B^(j+1) ≤ exp (2*B*j) := by
    refine (pow_le_pow_left₀ hb ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp B)) _).trans ?_
    rw [← exp_natCast_mul,exp_le_exp,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left hj₀ hb]
  have h₅ := fee_nonneg k
  have he := mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ h₅ (exp_pos _).le) h₃
    (by positivity) (by positivity)) h₄ (by positivity) (by positivity)
  have hv := mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ exp (-(n:ℝ)*j)*exp (j:ℝ)*exp (γ*j)^2)
  refine le_trans (le_of_eq ?_) (hv.trans ?_)
  · ring
  simp only [← exp_natCast_mul,← exp_add,exp_le_exp,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) j)]

variable {T q g x h}

theorem result (hZ : 1 ≤ Z) (hz : Record T q Z) (hp : T.Positive q.mean)
    (hL : T.legs.card ≤ j) (hc : Unchanged.Covered T g q.mean x k r B (exp (j:ℝ)))
    (hB : 1 ≤ B) {γ : ℝ} (hγ : 0 ≤ γ)
    (hr : ∀ i ∈ T.legs, 1 ≤ exp (γ*j)*√(q.mean (T.pair i)))
    (hu : base ∘ g = q.mean)
    {n M₀ : ℕ} (hprice : (1+3*(j:ℝ))*(fee k*(exp (-(n:ℝ)*j)*(Z^2*
      (exp (j:ℝ)*(4*exp (γ*j)^2*B^(j+1)))))) ≤ exp (-(M₀:ℝ)*j))
    (hh : Estimate q k r (exp (-(n:ℝ)*j)) h) :
    testNorm k 1 (pulse T g x h) ≤ exp (-(M₀:ℝ)*j) := by
  have h₀ : 1 ≤ exp (γ*j) := one_le_exp_iff.mpr (mul_nonneg hγ (Nat.cast_nonneg _))
  exact (charge hh hz hp hL hc hB h₀ (exp_pos _) hZ (exp_pos _).le
    (fun i hi => (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (hp.pair i))).mpr (hr i hi))
    hu).trans hprice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
