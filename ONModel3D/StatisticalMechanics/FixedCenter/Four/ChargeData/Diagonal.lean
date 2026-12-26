module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.ChargeData.Reading

/-! The diagonal cost input uses a free two-point function.
For the field-weighted sum the single-leg formula gives equality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.ChargeData

open Finset MeasureTheory Moderate
open Moderate.Coupling (Distinct)
open scoped InnerProductSpace

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h t : ℝ} {p : Site →+ T} {a b c d : Fin N}

open Cost (signal diagTest pairTest mag kernel plane triple)
open Pivot (f J u lift)
open Wick (mass)

open Stiffness.Predict (integrable_total radius_nonneg)

private theorem pair_le {V : Type} [Fintype V] {A : V → V → ℝ} {w : V → SpinSpace N}
    {g : (V → SpinSpace N) → ℝ} (hg : Continuous g) (hp : ∀ y, 0 ≤ g y)
    (b : Fin N) (i j : V) :
    mass A w (fun y => g y * y i b * y j b) 1 ≤ mass A w g 1 := by
  rw [mass, mass, Stiffness.Predict.shell, Stiffness.Predict.shell, Stiffness.Predict.total,
    Stiffness.Predict.total]
  refine mul_le_mul_of_nonneg_left (integral_mono
    (integrable_total (Pair.continuous_pair hg i j b) 1) (integrable_total hg 1)
    (fun σ => ?_)) (radius_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [mul_assoc]
  exact mul_le_of_le_one_right (hp _) (RealPair.coord_unit
    (r := 1) (fun _ => zero_le_one) (fun _ => le_rfl) σ i j b)

theorem mix_one (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (s h : ℝ) (c : Fin N)
    (S : Finset T) (x : S → ℝ) :
    Price.mix S (Record.law (pendantAction β p a b s h)) (signal c) (fun _ => 1) x =
      mass (J β p) (u a h) (f β p a b s h c S x) 1 := by
  have hx := Pivot.mass_f β p hab s h c S x (fun _ => 1)
  simp only [mul_one] at hx
  simp only [Price.mix, mul_one]
  exact hx.symm

theorem diag (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d) (hs : 0 ≤ s)
    (hh : 0 ≤ h) : Quote.Diag hd.ab (pendantAction β p a b s h) c h := by
  intro i
  refine Cost.diag_input hd.ab p hβ hs hh c i ?_ ?_ ?_
  · intro S x k
    have A := Pivot.model hβ p hd hs h S x
    rw [mix_diag β p hd.ab, Pair.two A.symm A.smooth A.flat A.free]
    exact Wick.through_nonneg A.ferro A.nonneg _ _ _
  · intro S x k
    have A := Pivot.model hβ p hd hs h S x
    rw [mix_diag β p hd.ab, mix_one β p hd.ab]
    exact pair_le A.smooth.continuous A.nonneg _ _ _
  · intro S x
    have A := Pivot.model hβ p hd hs h S x
    have ha := Pivot.f_flat_first β p b s h hd.ac S x
    rw [mix_mag β p hd, Pair.one A.symm A.smooth ha, Pivot.sum_u]
    simp only [mix_diag β p hd.ab, Pair.two A.symm A.smooth A.flat A.free, le_refl]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.ChargeData
end
