module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Slot
public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Polynomial
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Rest

/-! Separate the three distinguished components of the action. The
remaining factor is unchanged by every local rotation of these axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open LeeYang MeasureTheory
open Stiffness.Spectator (unit rest rest_congr axisEnergy continuous_rest)
open Stiffness.Slab (profile)
open FixedCenter.Large.Projection (Poly ev)
open FixedCenter.Large.Radial (Positive positive_one positive_X)
open MvPolynomial (X)
open ExternalField.Decay (graphAction continuous_coord abs_coord_le)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

def color : Fin 3 → Fin N := ![A.i, A.j, A.k]

omit [Fintype V] in
theorem color_injective : Function.Injective (color A) := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [color, A.ij, A.ik, A.jk, A.ij.symm, A.ik.symm, A.jk.symm]

def monomial (p : Degree V) (σ : V → Spin N) : ℝ :=
  ∏ s : Slot V, (σ s.2).val (color A s.1) ^ p s

theorem continuous_monomial (p : Degree V) : Continuous (monomial A p) :=
  continuous_finsetProd _ fun s _ => (continuous_coord _ _).pow (p s)

theorem abs_monomial_le (p : Degree V) (σ : V → Spin N) : |monomial A p σ| ≤ 1 := by
  rw [monomial, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun s _ => ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_coord_le _ _ σ)

theorem monomial_unit (s : Slot V) (σ : V → Spin N) :
    monomial A (unit s) σ = (σ s.2).val (color A s.1) := by
  rw [monomial, Finset.prod_eq_single s (fun t _ ht => by simp [unit, ht]) (fun h => False.elim (h
    (Finset.mem_univ s)))]
  simp [unit]

theorem monomial_add (p q : Degree V) (σ : V → Spin N) :
    monomial A (p + q) σ = monomial A p σ * monomial A q σ := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomial_nonneg {f : V → ℝ} (hf : 0 ≤ f) (p : Degree V) :
    0 ≤ mean (A.action f) (monomial A p) := by
  let P (s : Slot V) : Poly V N := X (s.2, color A s.1) ^ p s
  have hp (S : Finset (Slot V)) : Positive (∏ s ∈ S, P s) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact positive_one
    | insert s S hs ih =>
      rw [Finset.prod_insert hs]
      exact ((positive_X _).pow _).mul ih
  have h := Mark.read_nonneg A hf (hp Finset.univ)
  rw [Mark.read_apply] at h
  have he : ev (∏ s, P s) = monomial A p := by
    funext σ
    simp [monomial, P, ev]
  rwa [he] at h

def exterior (σ : V → Spin N) : ℝ :=
  rest A.i A.j A.k A.u A.v A.J σ + ∑ x, ∑ c, A.w x c * (σ x).val c

theorem continuous_exterior : Continuous (exterior A) :=
  continuous_rest.add (continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_coord _ _))

theorem exterior_congr {σ τ : V → Spin N} (h : ∀ x c, c ≠ A.i → c ≠ A.j → c ≠ A.k →
    (σ x).val c = (τ x).val c) : exterior A σ = exterior A τ := by
  rw [exterior, exterior, rest_congr A.ij A.ik A.jk h]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_)
  by_cases hi : c = A.i
  · simp [hi, A.free_i]
  by_cases hj : c = A.j
  · simp [hj, A.free_j]
  by_cases hk : c = A.k
  · simp [hk, A.free_k]
  rw [h x c hi hj hk]

variable (f : V → ℝ)

omit [Fintype V] in
theorem linkRate_nonneg (hf : 0 ≤ f) (l : Link V E) : 0 ≤ linkRate A f l := by
  rcases l with ⟨c,e | x⟩
  · exact A.ferro _
  · exact ite_nonneg (hf _) le_rfl

theorem action_split (σ : V → Spin N) :
    exterior A σ + (∑ l, linkRate A f l * monomial A (ends A l) σ) = A.action f σ := by
  have h (x : V) : ∑ c, (A.w + profile A.i f) x c * (σ x).val c =
      ∑ c, A.w x c * (σ x).val c + f x * (σ x).val A.i := by
    simp [profile, add_mul, Finset.sum_add_distrib]
  simp only [Frame.action, graphAction, Pi.zero_apply, zero_mul, sub_zero, h,
    Finset.sum_add_distrib, exterior, rest, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fin.sum_univ_three, linkRate, ends, fieldRate, monomial_add, monomial_unit]
  simp [color, axisEnergy]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
