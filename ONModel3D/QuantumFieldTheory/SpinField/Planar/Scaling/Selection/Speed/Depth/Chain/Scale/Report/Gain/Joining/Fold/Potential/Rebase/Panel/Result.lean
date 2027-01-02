module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Panel.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Remove
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Control the difference of two truncated marked covariances by exchanging the insertion for a common bounded test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Panel

open Finset PowerSeries WordJet
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Overlap.Interpolation (whole)
open scoped Classical

variable {k d n : ℕ} {C₀ D E r : ℝ}

section

variable {Ω : Type} {U : (Ω → Direction) → Direction} {g : Ω → Direction}
    {R : ℕ → (Ω → ℝ) →ₗ[ℝ] ℝ} {f : Ω → ℝ}

variable {P Q : (Ω → ℝ) →ₗ[ℝ] ℝ} {u v Z : Ω → ℝ} {a K ε : ℝ}

section

def Limited (P : (Ω → ℝ) →ₗ[ℝ] ℝ) (D : ℝ) :=
  ∀ f : Ω → ℝ, (∀ z, |f z| ≤ 1) → |P f| ≤ D

def Similar (P Q : (Ω → ℝ) →ₗ[ℝ] ℝ) (ε : ℝ) :=
  ∀ f : Ω → ℝ, (∀ z, |f z| ≤ 1) → |P f - Q f| ≤ ε

def Tested (P : (Ω → ℝ) →ₗ[ℝ] ℝ) (u : Ω → ℝ) (E : ℝ) :=
  ∀ f : Ω → ℝ, (∀ z, |f z| ≤ 1) → |P (u*f)| ≤ E

theorem extend (hP : Limited P D) (hK : 0 < K) (hf : ∀ z, |f z| ≤ K) :
    |P f| ≤ K*D := by
  have hu := hP (K⁻¹ • f) (fun z => by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hK),
      inv_mul_le_iff₀ hK,mul_one]
    exact hf z)
  rwa [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hK),inv_mul_le_iff₀ hK] at hu

theorem Similar.extend (h : Similar P Q ε) (hK : 0 < K) (hf : ∀ z, |f z| ≤ K) :
    |P f - Q f| ≤ K*ε :=
  Panel.extend (P := P-Q) (fun f hf => h f hf) hK hf

theorem replace (hP : Limited P D) (hu : Tested P (u-v) E)
    (hf : ∀ z, |f z| ≤ 1) :
    |reading P f u - reading P f v| ≤ 2*E*D := by
  have h₀ : ∀ z : Ω, |(1 : Ω → ℝ) z| ≤ 1 := by simp
  have h₁ := hu _ h₀
  rw [mul_one] at h₁
  rw [reading,reading,sub_sub_sub_comm,← sub_mul,← sub_mul,← map_sub,← map_sub,← sub_mul]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (hu f hf) (hP _ h₀) (abs_nonneg _) ((abs_nonneg _).trans (hu f hf)))
    (mul_le_mul h₁ (hP f hf) (abs_nonneg _) ((abs_nonneg _).trans h₁))).trans_eq (by ring)

theorem add_constant (P : (Ω → ℝ) →ₗ[ℝ] ℝ) (f u : Ω → ℝ) (a : ℝ) :
    reading P f (u+a • 1) = reading P f u := by
  rw [reading,reading,add_mul,smul_mul_assoc,one_mul,map_add,map_smul,map_add,map_smul]
  simp only [smul_eq_mul]
  ring

theorem product_error {x y X Y : ℝ} (hx : |x| ≤ D) (hy : |Y| ≤ E)
    (hu : |x-X| ≤ K) (hv : |y-Y| ≤ ε) :
    |x*y-X*Y| ≤ D*ε+K*E := by
  rw [show x*y-X*Y = x*(y-Y)+(x-X)*Y by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx hv (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hu hy (abs_nonneg _) ((abs_nonneg _).trans hu))

end

section

theorem limited (hp : Priced R g k D r) (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Limited (total R k) (count k * D) := by
  intro f hf
  rw [total_apply]
  refine bound le_rfl hD fun j hj => ?_
  exact (hp.row f hf j hj).trans (mul_le_of_le_one_right hD (pow_le_one₀ hr hr'))

theorem bridge (hP : Limited P D) (hQ : Limited Q D) (h : Similar P Q ε)
    (hK : 0 < K) (hz : ∀ z, |Z z| ≤ K) (hf : ∀ z, |f z| ≤ 1)
    (hu : Tested P (u-Z) E) (hv : Tested Q (v+a • 1-Z) E) :
    |reading P f u - reading Q f v| ≤ 4*D*(E+K*ε) := by
  have h₀ : ∀ z : Ω, |(1 : Ω → ℝ) z| ≤ 1 := by simp
  have he : ∀ z, |(Z*f) z| ≤ K := fun z => by
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf z)).trans (hz z)
  have ht : |reading P f Z - reading Q f Z| ≤ 4*D*K*ε := by
    rw [reading,reading,sub_sub_sub_comm]
    exact ((abs_sub ..).trans (add_le_add
      (product_error (extend hP hK he) (hQ _ h₀) (h.extend hK he) (h _ h₀))
      (product_error (extend hP hK hz) (hQ f hf) (h.extend hK hz) (h f hf)))).trans_eq (by ring)
  have hb := replace hQ hv hf
  rw [add_constant,abs_sub_comm] at hb
  exact ((abs_sub_le _ (reading P f Z) _).trans
    (add_le_add (replace hP hu hf) ((abs_sub_le _ (reading Q f Z) _).trans
      (add_le_add ht hb)))).trans_eq (by ring)

end

end

section

open Filter
open Meet (PositiveScale)
open Actual.Residual (absorb_nat)

variable {I : Type} {l : Filter I} {w : I → ℝ} {M : ℕ}

def omitted (k : ℕ) (D w : ℝ) := 4*count k^3*(w⁻¹^2)^2*(D*w)^(k+1)

def compared (k M : ℕ) (w : ℝ) := 4*(count k*w⁻¹^2)*(w^(M+5)+w⁻¹*w^(M+6))

theorem price (hw : PositiveScale l w) (hk : M+5 ≤ k) (D : ℝ) :
    ∀ᶠ s in l, omitted k D (w s) + (compared k M (w s) + omitted k D (w s)) ≤ w s^M := by
  filter_upwards [hw.pos,absorb_nat hw (by omega : M+4 < k+1)
    (16*count k^3*D^(k+1)),absorb_nat hw (by omega : M+4 < M+7) (16*count k)]
    with s hs hp ht
  have h₁ : omitted k D (w s)*w s^4 = 4*count k^3*D^(k+1)*w s^(k+1) := by
    rw [omitted,mul_pow D]
    field_simp
  have h₂ : compared k M (w s)*w s^4 = 8*count k*w s^(M+7) := by
    simp only [compared,pow_add]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (pow_pos hs 4)
  rw [add_mul,add_mul,h₁,h₂,← pow_add]
  linarith only [hp,ht]

end

section

variable {Ω : Type} {U : (Ω → Direction) → Direction} {g : Ω → Direction}
    {R : ℕ → (Ω → ℝ) →ₗ[ℝ] ℝ} {f : Ω → ℝ}

open Actual.Ancestor.Insert (pair)
variable {V : (Ω → Direction) → Direction} {h : Ω → Direction}
    {T : ℕ → (Ω → ℝ) →ₗ[ℝ] ℝ} {w a : ℝ} {M : ℕ} {Z : Ω → ℝ}

theorem result (hw : 0 < w) (hD : 0 < D) (hl : D*w ≤ 1)
    (hp : omitted k D w + (compared k M w + omitted k D w) ≤ w^M)
    (hu : Terms k U R) (hv : Terms k V T) (hf : ∀ z, |f z| ≤ 1)
    (h₁ : Priced R g k (w⁻¹^2) (D*w)) (h₂ : Priced T h k (w⁻¹^2) (D*w))
    (he : Similar (total R k) (total T k) (w^(M+6)))
    (hz : ∀ z, |Z z| ≤ w⁻¹)
    (ha : Tested (total R k) ((fun z => whole k (g z)) - Z) (w^(M+5)))
    (hb : Tested (total T k) ((fun z => whole k (h z)) + a • 1 - Z) (w^(M+5))) :
    |whole k (pair U f g) - whole k (pair V f h)| ≤ w^M := by
  have h₃ := hu.covariance h₁ (sq_nonneg _) (mul_pos hD hw).le hl hf
  have h₄ := hv.covariance h₂ (sq_nonneg _) (mul_pos hD hw).le hl hf
  have h₅ := bridge (limited h₁ (sq_nonneg _) (mul_pos hD hw).le hl)
    (limited h₂ (sq_nonneg _) (mul_pos hD hw).le hl) he (inv_pos.mpr hw) hz hf ha hb
  rw [abs_sub_comm] at h₃
  exact ((abs_sub_le ..).trans (add_le_add h₃ ((abs_sub_le ..).trans
    (add_le_add h₅ h₄)))).trans hp

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Panel
end
