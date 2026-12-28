module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Path

/-! The original positive neutral reading pays for the denominator
all along each path. The weights of the magnetic legs are charged
only at the common starting configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal

open Critical Heat Filter NonGaussian Set

variable {N : ℕ} {s d K Δ e C B κ r : ℝ} {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {t : ℝ} {P Q : FieldLaw 2} {x : Table N s}

def unmarkedPath (x : Table N s) (P : FieldLaw 2) (i : Fin (2*x.n)) (r : ℝ) : ℝ :=
  x.plain P (Origin.inward x.x (x.x i) r)

def markedPath (x : Table N s) (P : FieldLaw 2) (i : Fin (2*x.n)) (r : ℝ) : ℝ :=
  x.marked P (Origin.inward x.x (x.x i) r)

theorem base (x : Table N s) (i : Fin (2*x.n)) (P : FieldLaw 2) :
    unmarkedPath x P i 1 = x.plain P x.x ∧ markedPath x P i 1 = x.marked P x.x := by
  have he : Origin.inward x.x (x.x i) 1 = x.x := by funext j; simp [Origin.inward]
  simp only [unmarkedPath,markedPath,he,and_self]

theorem Payment.motion (hm : Payment x P Δ C K B d) (hB : 0 ≤ B)
    (hf : Consistent ν S p Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    (hd : Bond.Detected Q Δ e) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (ht : 0 < t) (hΔ : 0 ≤ Δ) (i : Fin (2*x.n)) (hr : r ∈ Ioc (0:ℝ) 1) :
    1 ≤ B * unmarkedPath x P i r ^ 2 := by
  have hmono := Origin.antitone hf hν hS hp hb hd h ht
    (Sign.neutral x.n) x.factors.injective (x.x i)
  have hlo : x.plain P x.x ≤ unmarkedPath x P i r := by
    have he := hmono hr.1 zero_lt_one hr.2
    rw [Origin.original] at he
    exact he.trans (mul_le_of_le_one_left (Sign.nonneg hν hS hp h (hb.tendsto_T hν hp) ht.le
      (Sign.neutral x.n) (Origin.injective x.factors.injective (x.x i) hr.1))
      (Real.rpow_le_one hr.1.le hr.2 (mul_nonneg hΔ (Nat.cast_nonneg _))))
  exact hm.square.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.positive.le hlo 2) hB)

theorem Payment.initial (h : Payment x P Δ C K B d) (hκ : 0 ≤ κ)
    (hu : x.plain P x.x ≤ B) :
    |x.value P κ| ≤ B * |(x.marked P x.x - x.plain P x.x) / x.plain P x.x| := by
  have hw := weight_pos x.factors κ
  rw [Table.value,abs_mul,abs_of_pos hw,abs_div,abs_of_pos h.positive]
  refine (mul_le_of_le_one_left (abs_nonneg _) (weight_le_one x.factors hκ)).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ h.positive,mul_comm]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal
