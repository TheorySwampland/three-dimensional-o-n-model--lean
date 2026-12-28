module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Axial.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-! Each squared diagonal difference contributes a fourth power.
Keeping the first two time steps explicit avoids division by a possible
zero eigenvalue of the transfer operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

open Spectrum
variable {ν : Grid.Law} {t i : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Layer ν t H} {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    {J : Joint L K} {w : HalfWord t}

open Diagonal (Table axial difference)

omit [T2Space K] in
private theorem integral_fourth {μ : Measure K} [IsFiniteMeasure μ] (f : ℤ → ℝ)
    {F Z : K → ℂ} (hF : Continuous F) (hZ : Continuous Z)
    (h : ∀ r : ℕ, (f ((r:ℤ)-2) : ℂ) = ∫ x, F x * Z x ^ r ∂μ) :
    (difference f 0 : ℂ) = ∫ x, F x * (1 - Z x)^4 ∂μ := by
  have hi (r : ℕ) : Integrable (fun x => F x * Z x ^ r) μ :=
    (hF.mul (hZ.pow r)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (x) : F x * (1-Z x)^4 =
      F x * Z x ^ 4 - 4 * (F x * Z x ^ 3) + 6 * (F x * Z x ^ 2) -
        4 * (F x * Z x ^ 1) + F x * Z x ^ 0 := by ring
  simp_rw [he]
  have h₁ : Integrable (fun x => F x * Z x ^ 4 - 4 * (F x * Z x ^ 3)) μ :=
    (hi 4).sub ((hi 3).const_mul (4:ℂ))
  have h₂ : Integrable (fun x => F x * Z x ^ 4 - 4 * (F x * Z x ^ 3) +
      6 * (F x * Z x ^ 2)) μ := h₁.add ((hi 2).const_mul (6:ℂ))
  have h₃ : Integrable (fun x => F x * Z x ^ 4 - 4 * (F x * Z x ^ 3) +
      6 * (F x * Z x ^ 2) - 4 * (F x * Z x ^ 1)) μ := h₂.sub ((hi 1).const_mul (4:ℂ))
  rw [integral_add h₃ (hi 0), integral_sub h₂ ((hi 1).const_mul (4:ℂ)),
    integral_add h₁ ((hi 2).const_mul (6:ℂ)), integral_sub (hi 4) ((hi 3).const_mul (4:ℂ))]
  simp only [integral_const_mul, ← h]
  norm_num [difference]

def stencil (c : Table) (e n j : ℤ) : ℝ :=
  difference (fun r => c (n+r) (j+r*e)) 0

def symbol (J : Joint L K) (i : Fin 3) (e : ℤ) (x : K) : ℂ :=
  phase J i (-2*e) x * (1 - (J.level x : ℂ) * phase J i e x)^4

theorem symbol_continuous (J : Joint L K) (i : Fin 3) (e : ℤ) :
    Continuous (symbol J i e) :=
  (phase_continuous J i _).mul ((continuous_const.sub
    ((Complex.continuous_ofReal.comp J.level.continuous).mul (phase_continuous J i _))).pow 4)

theorem phase_nat (J : Joint L K) (i : Fin 3) (e : ℤ) (r : ℕ) (x : K) :
    phase J i ((r:ℤ)*e) x = phase J i e x ^ r := by
  induction r with
  | zero => simp [phase_zero]
  | succ r ih =>
    rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

def Represents (J : Joint L K) (i : Fin 3) (w : HalfWord t) (c : Table)
    (a : ℤ) (g : K → ℂ) : Prop :=
  ∀ (n : ℕ) (j : ℤ), (c (n+a) j : ℂ) =
    ∫ x, (J.level x : ℂ)^n * phase J i j x * g x ∂J.μ (L.V w)

theorem represents_axial (J : Joint L K) (hi : i ≠ t) (w : HalfWord t) :
    Represents J i w (axial ν t i w) 0 (fun _ => 1) := by
  intro n j
  simpa only [add_zero, mul_one, phase] using moment J hi w n j

theorem Represents.stencil {c : Table} {a : ℤ} {g : K → ℂ}
    (h : Represents J i w c a g) (hg : Continuous g) (e : ℤ) :
    Represents J i w (Axial.stencil c e) (a+2) (fun x => g x * symbol J i e x) := by
  intro n j
  let F := fun x => (J.level x : ℂ)^n * phase J i j x * g x * phase J i (-2*e) x
  let Z := fun x => (J.level x : ℂ) * phase J i e x
  have hlevel := Complex.continuous_ofReal.comp J.level.continuous
  have hF : Continuous F := (((hlevel.pow _).mul (phase_continuous J i _)).mul hg).mul
    (phase_continuous J i _)
  have hZ : Continuous Z := hlevel.mul (phase_continuous J i e)
  let f := fun r => c ((n+(a+2))+r) (j+r*e)
  have hm (r : ℕ) : (f ((r:ℤ)-2) : ℂ) = ∫ x, F x * Z x ^ r ∂J.μ (L.V w) := by
    rw [show f ((r:ℤ)-2) = c ((↑(n+r):ℤ)+a) (j + -2*e + (r:ℤ)*e) by
      unfold f
      congr 1 <;> push_cast <;> ring, h]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [phase_add, phase_add, phase_nat, pow_add]
    unfold F Z
    rw [mul_pow]
    ring
  refine (integral_fourth f hF hZ hm).trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [F, Z, symbol, mul_assoc]

def polynomial (u y : ℝ) : ℝ := 1 - 2 * u * y + u^2

theorem polynomial_pos {u y : ℝ} (hu : 0 ≤ u) (hy : y < 1) : 0 < polynomial u y := by
  rcases hu.eq_or_lt with rfl | hp
  · norm_num [polynomial]
  rw [show polynomial u y = (1-u)^2 + 2*u*(1-y) by unfold polynomial; ring]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) (sub_pos.mpr hy))

theorem symbol_pair (J : Joint L K) (i : Fin 3) (x : K) :
    symbol J i (-1) x * symbol J i 1 x =
      (polynomial (J.level x) (cosine J i x) : ℂ)^4 := by
  have hu : phase J i (-1) x * phase J i 1 x = 1 := by
    rw [← phase_add, neg_add_cancel, phase_zero]
  have hs : phase J i (-1) x + phase J i 1 x = (2:ℂ) * (cosine J i x : ℂ) := by
    rw [add_comm, phase_neg, Complex.add_conj, cosine]
    push_cast
    rfl
  have he : (1 - (J.level x : ℂ) * phase J i (-1) x) *
      (1 - (J.level x : ℂ) * phase J i 1 x) =
      (polynomial (J.level x) (cosine J i x) : ℂ) := by
    unfold polynomial
    push_cast
    linear_combination (J.level x : ℂ)^2 * hu - (J.level x : ℂ) * hs
  rw [symbol, symbol, mul_mul_mul_comm, ← phase_add,
    show (-2:ℤ)*(-1) + -2*1 = 0 by norm_num, phase_zero, one_mul, ← mul_pow, he]

theorem d_stencil (c : Diagonal.Table) : Diagonal.d c = stencil (stencil c (-1)) 1 := by
  funext n j
  rw [Diagonal.d_eq, Diagonal.repair, stencil]
  apply congrArg (fun f => Diagonal.difference f 0)
  funext k
  unfold stencil
  simp only [mul_one, mul_neg_one, sub_eq_add_neg]

theorem represents_d (J : Joint L K) (hi : i ≠ t) (w : HalfWord t) :
    Represents J i w (Diagonal.d (axial ν t i w)) 4
      (fun x => (polynomial (J.level x) (cosine J i x) : ℂ)^4) := by
  have h := (represents_axial J hi w).stencil continuous_const (-1)
  simp only [zero_add, one_mul] at h
  rw [d_stencil]
  simpa only [show (2:ℤ)+2 = 4 by norm_num, symbol_pair] using
    h.stencil (symbol_continuous J i (-1)) 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial
end
