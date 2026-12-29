module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Skew
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Twin

/-! In the uncontracted initial test, both orientations of the
quadratic coefficient pay one locally integrable price per moving
location, independently of the relative radial order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

namespace Initial

variable {a : Sheet} {R : Region a} {M : ℝ}

open Thermal.Dose.Neutral.Dipole (vacuum)
open Thermal.Dose.Neutral.Fourier (Label Cut charge)
open Thermal.Dose.Leg.Insert (neutral)
open Double (wedge skew)

theorem wedge_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ‖wedge x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [← real_inner_self_eq_norm_sq,Double.wedge_inner,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,mul_pow,real_inner_comm y x]
  exact sub_le_self _ (mul_self_nonneg _)

private theorem four_mem {u : Location × Location} (hu : u ∈ R.clear) (i : Fin 4) :
    four u i ∈ R.left ∪ R.right := by
  fin_cases i
  · exact Or.inl hu.1.1.1
  · exact Or.inr hu.1.1.2
  · exact Or.inl hu.1.2.1
  exact Or.inr hu.1.2.2

def singularity (Δ : ℝ) (u : Location × Location) :=
  cross Δ u.1.1 u.2.1 * cross Δ u.1.2 u.2.2

theorem piece_bound (p : Profile K Δ) (hM : Bounds Δ M R) {u : Location × Location}
    (hu : u ∈ R.clear) (b : Bool) :
    ‖piece K Δ a u b‖ ≤ (cost M 4 * cost M (4+a.n)) * singularity Δ u := by
  have hd := lt_trans (show (0:ℝ) < 1/2 by norm_num) p.lower
  obtain ⟨d,h₁,h₁'⟩ := small_four hu hd hM b
  obtain ⟨e,h₂,h₂'⟩ := small_four hu hd hM (!b)
  have hpos : 0 < ∏ i, d i := Finset.prod_pos fun i _ => h₁.pos i
  have hpos' : 0 < ∏ i, e i := Finset.prod_pos fun i _ => h₂.pos i
  have hx := (le_div_iff₀' hpos).mpr (h₁.cosine_bound (head_good (R.quad hu)) p hM
    (fun i => Or.inl (four_mem hu i)))
  have hy := (le_div_iff₀' hpos').mpr (h₂.join_bound (R.quad hu) p hM (four_mem hu))
  rw [h₁',div_inv_eq_mul] at hx
  rw [h₂',div_inv_eq_mul] at hy
  refine (wedge_le _ _).trans ((mul_le_mul hx hy (norm_nonneg _)
    ((norm_nonneg _).trans hx)).trans_eq ?_)
  cases b <;> simp only [Bool.not_true,Bool.not_false,ite_true,ite_eq_right Bool.false_ne_true,
    singularity] <;> ring

theorem quadratic_bound (p : Profile K Δ) (hM : Bounds Δ M R)
    {u : Location × Location} (hu : u ∈ R.clear) :
    ‖quadratic K Δ a u‖ ≤ (cost M 4 * cost M (4+a.n)) * singularity Δ u := by
  rw [quadratic,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := (norm_add_le _ _).trans
    (add_le_add (piece_bound p hM hu true) (piece_bound p hM hu false))
  linarith only [h]

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
