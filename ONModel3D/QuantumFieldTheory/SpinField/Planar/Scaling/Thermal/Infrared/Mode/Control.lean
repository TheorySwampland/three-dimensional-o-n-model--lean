module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Trial

/-! At one mesh, a small determinant gives the doubled dipole relation,
control of every bounded angular reading, and a lower comparison with a
fixed clipping of the magnetic dipole. No matrix entry is divided out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Filter MeasureTheory

private theorem cross {x y p q z : ℝ} (h : |x*y-p*q| ≤ z) :
    |x| * |y| ≤ |p| * |q| + z := by
  rw [← abs_mul, ← abs_mul]
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans h))

private theorem compare {a b x y p q δ : ℝ}
    (hx : |p-a| ≤ δ) (hy : |q-b*a| ≤ δ) (h : |p*y-q*x| ≤ δ) :
    |a * (y-b*x)| ≤ δ * (1+|y|+|x|) := by
  have he : a * (y-b*x) = (p*y-q*x) + (-(p-a))*y + (q-b*a)*x := by ring
  rw [he, mul_add, mul_add, mul_one]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h ?_)) ?_)
  · rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)

def signal (R : Row) (G : ℝ → ℝ) (H A : Dipole) (r x z : ℝ) : ℝ :=
  z * covariance R.field G H A r x

def pickup (R : Row) (G : ℝ → ℝ) (H A : Dipole) (r x z T : ℝ) : ℝ :=
  z * entry R G H r (clipped T (R.test G A x))

structure Control (R : Row) (G : ℝ → ℝ) (H A : Dipole) (r x z e a N T ε : ℝ) : Prop where
  step : |a * (signal R G H A r (2*x) z - (2:ℝ)^(-e) * signal R G H A r x z)| ≤
    ε * (1 + |signal R G H A r (2*x) z| + |signal R G H A r x z|)
  upper : ∀ Y, angle R x Y → a/2 * |z * entry R G H r Y| ≤ N * |signal R G H A r x z| + ε
  lower : a/2 * |signal R G H A r x z| ≤ 2*a * |pickup R G H A r x z T| + ε

variable {R : Row} {G : ℝ → ℝ} {H A : Dipole}
  {a e γ B y z r N T ε : ℝ} {k : ℕ}

private theorem clip_pair (R : Row) (G : ℝ → ℝ) (H A : Dipole) (y x T : ℝ) :
    entry R G H y (clipped T (R.test G A x)) =
      covariance R.field G H A y x - entry R G H y (tail R G A x T) := by
  have he : entry R G H y (tail R G A x T) = entry R G H y (R.test G A x) -
      entry R G H y (clipped T (R.test G A x)) := by
    simp only [entry, pairing, tail, ContinuousMap.sub_apply, mul_sub]
    exact integral_sub (integrable_mul ..) (integrable_mul ..)
  rw [he,entry_test,sub_sub_cancel]

theorem control (hr : Reference R G H A e a N T y k ε)
    (hm : Minor R G H A e γ B r y k) (ha : 0 < a) (hT : 0 < T)
    (hz : 0 < z) (he : ε ≤ a/4) (hc : z * (B * power (-(e+2*γ)) k * R.cost G H r y) ≤ ε) :
    Control R G H A r (2^k*y) z e a N T ε := by
  let x := 2^k*y
  let p := power e k * covariance R.field G H A y x
  let c := signal R G H A r x z
  have hu (Y : Observable) (hY : Y = R.test G A (2*x) ∨ angle R x Y ∨
      ∃ T > (0:ℝ), Y = clipped T (R.test G A x)) :
      |p * (z * entry R G H r Y) - power e k * entry R G H y Y * c| ≤ ε := by
    have hh := (mul_le_mul_of_nonneg_left (hm Y hY) hz.le).trans hc
    simp only [entry_test] at hh
    rw [← abs_of_pos hz, ← abs_mul, mul_sub, mul_left_comm z (power e k * _),
      mul_left_comm z (power e k * _)] at hh
    exact hh
  have hd := abs_le.mp hr.main
  have hp : a/2 ≤ |p| := by
    refine le_trans ?_ (le_abs_self p)
    unfold p x
    linarith only [hd.1,ha,he]
  have hp' : |p| ≤ 2*a := by
    unfold p x
    exact abs_le.mpr ⟨by linarith only [hd.1,he,ha], by linarith only [hd.2,he,ha]⟩
  constructor
  · have hv := hu _ (.inl rfl)
    rw [entry_test, entry_test] at hv
    exact compare hr.main hr.next hv
  · intro Y hy
    exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans
      ((cross (hu Y (.inr (.inl hy)))).trans
        (add_le_add (mul_le_mul_of_nonneg_right (hr.bounded Y hy) (abs_nonneg _)) le_rfl))
  · let Y := clipped T (R.test G A x)
    have hv := hu Y (.inr (.inr ⟨T,hT,rfl⟩))
    have hq : a/2 ≤ |power e k * entry R G H y Y| := by
      refine le_trans ?_ (le_abs_self _)
      unfold Y
      rw [clip_pair, mul_sub]
      exact le_trans (by unfold x; linarith only [hd.1,he] :
        a/2 ≤ power e k * covariance R.field G H A y x - a/4)
        (sub_le_sub_left (abs_le.mp hr.clip).2 _)
    rw [abs_sub_comm] at hv
    exact (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans
      ((cross hv).trans (add_le_add (mul_le_mul_of_nonneg_right hp' (abs_nonneg _)) le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
