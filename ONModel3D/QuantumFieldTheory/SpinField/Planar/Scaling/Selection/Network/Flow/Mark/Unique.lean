module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Leading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Wave

/-! A growing frequency determines the leading coefficient uniquely in the real or the stationary algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period Letter.Period.Magnetic Germ
open Slot (bound_sub decay_unique)

variable {J : Type} [CommRing J] [Algebra ℝ J] {α h : J} {γ : ℝ}

def Expands (α : J) : Prop := ∀ c : J,
  WeakBound (fun n : ℕ => α^n*c) → c = 0

theorem expands_real {a : ℝ} (ha : 1 < a) : Expands a := by
  intro c hc
  by_contra h
  obtain ⟨C,hC⟩ := hc LinearMap.id
  have hp := abs_pos.mpr h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C / |c|) ha
  have ht : |a^n*c| ≤ C := hC n
  rw [abs_mul,abs_of_pos (pow_pos (one_pos.trans ha) _)] at ht
  exact ht.not_gt ((div_lt_iff₀ hp).mp hn)

theorem expands_sample {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : ι → MvPowerSeries ι ℝ) (M : ℕ) {a : (ι → ℝ) → ℝ} (ha : 1 < a 0) :
    Expands (sample D M a) := by
  intro c hc
  have he := decay_unique D M a ha hc (fun n => by
    rw [pow_succ']
    exact mul_assoc (sample D M a) ((sample D M a)^n) c) 0
  simpa only [pow_zero,one_mul] using he

theorem Expands.identify (ha : Expands α) {x y : ℕ → J} {p q : J}
    (hx : WeakBound fun n => x n - α^n*p) (hy : WeakBound fun n => y n - α^n*q)
    (he : ∀ n, x n = y n) : p = q := by
  apply sub_eq_zero.mp
  apply ha
  have ht := bound_sub hy hx
  have he' (n : ℕ) : (y n - α^n*q) - (x n - α^n*p) = α^n*(p-q) := by
    rw [he,mul_sub]
    abel
  change WeakBound (fun n : ℕ => (y n - α^n*q) - (x n - α^n*p)) at ht
  simpa only [he'] using ht

variable {X : Type} [AddCommGroup X] [Module J X] {T : Module.End J X}
    {x y p q : X} {O P : X →ₗ[J] J}

theorem Asymptotic.weighted (h₀ : Asymptotic T γ h x p O) :
    WeakBound fun n : ℕ => γ^n • O ((T^n) x) - (algebraMap ℝ J γ * h)^n * O p := by
  have he (n : ℕ) : γ^n • (O ((T^n) x) - h^n * O p) =
      γ^n • O ((T^n) x) - (algebraMap ℝ J γ * h)^n * O p := by
    simp only [Algebra.smul_def,map_pow,mul_sub,mul_pow,mul_assoc]
  simpa only [Asymptotic,he] using h₀

theorem Asymptotic.equal (hx : Asymptotic T γ h x p O) (hy : Asymptotic T γ h y q P)
    (ha : Expands (algebraMap ℝ J γ * h))
    (he : ∀ n : ℕ, O ((T^n) x) = P ((T^n) y)) : O p = P q :=
  ha.identify hx.weighted hy.weighted fun n => congrArg (γ^n • ·) (he n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
