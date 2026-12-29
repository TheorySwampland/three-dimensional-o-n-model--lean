module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Remove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The marks of one concentric chain. Every mark except the last one gains
the twentieth power of the scale, the last one costs one constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory MvPolynomial Finset
open Stress (magneticExtension)
open Equator.Rigid (normalizedKernel)

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ A₀ M R : ℝ} {B : ℕ}
    {κ : Type} [Fintype κ] {k : Kit κ} {c : Point 2} {X : Table}

/-- The two effects of one elimination on the common price. -/
def Kit.Works (k : Kit κ) (hν : IsFreeBoundaryState betaChi ν) (F : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (Δ A₀ : ℝ) (B : ℕ) : Prop :=
  ∀ {X : Table} {M : ℝ}, X ∈ Clean (Ball 0 unit) → Moved hν F p Q Δ X 0 unit M →
    let Z := cut (normalizedKernel Q) Δ k.entry k.inner k.outer X
    Z ∈ Clean (Ball 0 unit) ∧ Moved hν F p Q Δ Z 0 unit (A₀*M) ∧
      Moved hν F p Q Δ Z 0 (B*unit) (((B:ℝ)⁻¹)^20 * M)

theorem clean_zoom {v : Point 2} {t r : ℝ} (ht : 0 < t) (hX : X ∈ Clean (Ball c r)) :
    zoom Δ v t X ∈ Clean (Ball (v + t • c) (t*r)) := by
  have hi : Function.Injective fun x : Point 2 => v + t • x :=
    (add_right_injective v).comp (smul_right_injective _ ht.ne')
  refine clean_mono ?_ (clean_push _ hi.injOn hX)
  rintro _ ⟨x,hx,rfl⟩
  change radius (v + t • x - (v + t • c)) < t*r
  rw [add_sub_add_left_eq_sub,← smul_sub,Stress.Geometry.radius_smul ht.le]
  exact mul_lt_mul_of_pos_left hx ht

theorem ball_mono {r r' : ℝ} (h : r ≤ r') : Ball c r ⊆ Ball c r' := fun x hx => by
  change radius (x - c) < r at hx
  exact hx.trans_le h

/-- One mark. -/
theorem mark_moved (hk : k.Works hν F p Q Δ A₀ B) (hR : 0 < R)
    (hX : X ∈ Clean (Ball c (R*unit))) (hM : Moved hν F p Q Δ X c (R*unit) M) :
    mark (normalizedKernel Q) Δ k c R X ∈ Clean (Ball c (R*unit)) ∧
      Moved hν F p Q Δ (mark (normalizedKernel Q) Δ k c R X) c (R*unit) (A₀*M) ∧
      Moved hν F p Q Δ (mark (normalizedKernel Q) Δ k c R X) c (R*(B*unit))
        (((B:ℝ)⁻¹)^20 * M) := by
  have ht : 0 < R⁻¹ := inv_pos.mpr hR
  have h₁ := clean_zoom (Δ := Δ) (v := -(R⁻¹ • c)) ht hX
  have h₂ := hM.zoom (v := -(R⁻¹ • c)) ht hX
  rw [neg_add_cancel,inv_mul_cancel_left₀ hR.ne'] at h₁ h₂
  obtain ⟨h₃,h₄,h₅⟩ := hk h₁ h₂
  have h₆ := clean_zoom (Δ := Δ) (v := c) hR h₃
  have h₇ := h₄.zoom (v := c) hR h₃
  rw [smul_zero,add_zero] at h₆ h₇
  refine ⟨h₆,h₇,?_⟩
  by_cases hB : 1 ≤ B
  · have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
    have h₈ := h₅.zoom (v := c) hR (clean_mono (ball_mono
      (le_mul_of_one_le_left unit_pos.le hB')) h₃)
    rwa [smul_zero,add_zero] at h₈
  · intro h _ hf
    have h₀ : B = 0 := by omega
    have := hf.size
    rw [h₀,Nat.cast_zero,zero_mul,mul_zero] at this
    exact this.false.elim

/-- The marks of one chain. Only the last one does not gain. -/
theorem run_moved (hk : k.Works hν F p Q Δ A₀ B) (hB : 1 ≤ B) (hR : 0 < R)
    (hX : X ∈ Clean (Ball c (R*unit))) (hM : Moved hν F p Q Δ X c (R*unit) M) (n : ℕ) :
    run (normalizedKernel Q) Δ k B c R (n+1) X ∈ Clean (Ball c (R*B^n*unit)) ∧
      Moved hν F p Q Δ (run (normalizedKernel Q) Δ k B c R (n+1) X) c (R*B^n*unit)
        (A₀*((((B:ℝ)⁻¹)^20)^n * M)) := by
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0:ℝ) < B := by linarith only [hB']
  have key (n : ℕ) : run (normalizedKernel Q) Δ k B c R n X ∈ Clean (Ball c (R*B^n*unit)) ∧
      Moved hν F p Q Δ (run (normalizedKernel Q) Δ k B c R n X) c (R*B^n*unit)
        ((((B:ℝ)⁻¹)^20)^n * M) := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one,pow_zero,one_mul]
      exact ⟨hX,hM⟩
    | succ n ih =>
      obtain ⟨h₁,_,h₂⟩ := mark_moved hk (mul_pos hR (pow_pos hBpos n)) ih.1 ih.2
      have he : R*(B:ℝ)^n*(B*unit) = R*B^(n+1)*unit := by ring
      rw [he] at h₂
      have hle : R*(B:ℝ)^n*unit ≤ R*B^(n+1)*unit := by
        rw [← he]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left unit_pos.le hB') (by positivity)
      refine ⟨clean_mono (ball_mono hle) h₁,?_⟩
      · have hp : (((B:ℝ)⁻¹)^20)^(n+1) * M = ((B:ℝ)⁻¹)^20 * ((((B:ℝ)⁻¹)^20)^n * M) := by ring
        rw [hp]
        exact h₂
  obtain ⟨h₁,h₂,_⟩ := mark_moved hk (mul_pos hR (pow_pos hBpos n)) (key n).1 (key n).2
  exact ⟨h₁,h₂⟩

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
