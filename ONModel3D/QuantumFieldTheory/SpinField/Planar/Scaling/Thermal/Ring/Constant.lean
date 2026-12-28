module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Window

/-! Separate the width dependence of all three estimates in
`temperature/window.md` (4). Both remaining constants depend only
on the collar, the charge and the two comparison constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring

open Filter

/-- Coefficient of the fourth-harmonic lower bound, independent of `K`. -/
def amplitude (B : ℕ) (c d M : ℝ) : ℝ := c * (((32 * (B : ℝ)) ^ 3)⁻¹) ^ d / M

/-- A positive constant for the numerator of the mass estimate. -/
def offset (B : ℕ) (c d M A : ℝ) : ℝ := max 1 (Real.log (A ^ 4 / amplitude B c d M))

variable {B K : ℕ} {β c d M A : ℝ}

theorem amplitude_pos (hB : 8 < B) (hc : 0 < c) (hM : 0 < M) :
    0 < amplitude B c d M := by
  unfold amplitude
  positivity

theorem offset_pos : 0 < offset B c d M A := zero_lt_one.trans_le (le_max_left _ _)

private theorem factor :
    c * inner B K ^ d / M = amplitude B c d M * (K : ℝ) ^ (-d) := by
  rw [inner, Real.div_rpow (by positivity) (by positivity), amplitude,
    Real.rpow_neg (Nat.cast_nonneg _)]
  simp only [div_eq_mul_inv]
  ring

private theorem numerator (hB : 8 < B) (hK : 256 ≤ K)
    (hc : 0 < c) (hM : 0 < M) (hA : 0 < A) :
    Real.log (M * (A * patches K) ^ 4 / (c * inner B K ^ d)) ≤
      offset B c d M A + 4 * Real.log (patches K) + d * Real.log K := by
  have hk : (0 : ℝ) < K := by positivity
  have hp : 0 < patches K := by unfold patches; positivity
  have ha := amplitude_pos (d := d) hB hc hM
  have hratio : M * (A * patches K) ^ 4 / (c * inner B K ^ d) =
      (A * patches K) ^ 4 / (c * inner B K ^ d / M) := by
    rw [div_div_eq_mul_div, mul_comm M]
  rw [hratio, factor]
  refine le_trans (b := Real.log (A ^ 4 / amplitude B c d M) +
    4 * Real.log (patches K) + d * Real.log K) ?_ ?_
  · rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hA.ne' hp.ne', Real.log_mul ha.ne' (by positivity),
      Real.log_rpow hk, Real.log_div (by positivity) ha.ne', Real.log_pow]
    norm_num
    exact le_of_eq (by ring)
  · exact add_le_add_left (add_le_add_left (le_max_right _ _) _) _

/-- Te7 with all dependence on the integer ring parameter displayed.
The constants `amplitude` and `offset` are positive and use neither
the maximal dose nor the lattice sequence. -/
theorem Window.expanded {m : ℝ → ℝ} {T : ℕ → ℝ} {u : ℕ → ℕ}
    (w : Window β m B K M A) {ι : Type*} {l : Filter ι} [l.NeBot] {j : ι → ℕ}
    (hβ : 0 < β) (hu : Tendsto u atTop atTop)
    (hT : Tendsto (fun i => T (u i)) atTop atTop)
    (hj : Tendsto j l atTop) (hc : 0 < c) {Q : ℝ}
    (hwall : Wall l j (c * inner B K ^ d) (w.pairing T u Q))
    {q : ℕ → ℝ} (hq : ∀ᶠ i in atTop, q i ∈ Set.Icc 0 Q)
    (hm : IsBoundedUnder (· ≥ ·) atTop (fun i => rate β T m (u i) (q i))) :
    amplitude B c d M * (K : ℝ) ^ (-d) ≤
      liminf (fun i => w.fourth (radius B K (u i)) (temperature β T (u i) (q i))) atTop ∧
    amplitude B c d M ^ (1 / 4 : ℝ) * (K : ℝ) ^ (-d / 4) ≤
      liminf (fun i => w.first (radius B K (u i)) (temperature β T (u i) (q i))) atTop ∧
    limsup (fun i => rate β T m (u i) (q i)) atTop ≤
      (offset B c d M A + 4 * Real.log (patches K) + d * Real.log K) /
        (4 * ((K : ℝ) - 21) * width B K) := by
  obtain ⟨hfourth, hfirst, hrate⟩ := w.moving hβ hu hT hj hc hwall hq hm
  have ha := amplitude_pos (d := d) w.collar hc w.moment_pos
  rw [factor] at hfourth hfirst
  rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
    show -d * (1 / 4 : ℝ) = -d / 4 by ring] at hfirst
  have hk : (256 : ℝ) ≤ K := by exact_mod_cast w.size
  have hden := mul_pos (by linarith : 0 < 4 * ((K : ℝ) - 21)) (width_pos w.collar w.size)
  exact ⟨hfourth, hfirst, hrate.trans (div_le_div_of_nonneg_right
    (numerator w.collar w.size hc w.moment_pos w.transfer_pos) hden.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring
