module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Depth

/-! A relative two-row error propagates a single subsequential limit both
inwards and outwards. The coefficient on the unknown reading can be
absorbed before taking limits, including at a zero leading amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Filter
open scoped Topology

private theorem transfer {u v : ℕ → ℝ} {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : Tendsto u atTop (𝓝 x))
    (h : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, |a*v i-b*u i| ≤ ε*(1+|v i|+|u i|)) :
    Tendsto v atTop (𝓝 (b*x/a)) := by
  let D := |x|+1
  let B := (a*(1+D)+2*b*D)/a
  have hd : 0 < D := by unfold D; positivity
  have hu : ∀ᶠ i in atTop, |u i| ≤ D := hx.abs.eventually_le_const (lt_add_one _)
  have hv : ∀ᶠ i in atTop, |v i| ≤ B := by
    filter_upwards [hu,h _ (half_pos ha)] with i hi hh
    have ht := (abs_sub_abs_le_abs_sub _ _).trans hh
    rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb] at ht
    unfold B
    rw [le_div_iff₀ ha]
    linarith only [ht,mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ a+2*b)]
  have hr : Tendsto (fun i => a*v i-b*u i) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hp : 0 < 1+B+D := by unfold B; positivity
    filter_upwards [hu,hv,h _ (by positivity : 0 < ε/(2*(1+B+D)))] with i hi hj hi'
    rw [Real.dist_eq,sub_zero]
    refine hi'.trans_lt ((mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl hj) hi) (by positivity)).trans_lt ?_)
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith only [mul_pos hε hp]
  have ht := (hr.add (hx.const_mul b)).div_const a
  rw [zero_add] at ht
  exact ht.congr fun i => by
    rw [sub_add_cancel, mul_div_cancel_left₀ _ ha.ne']

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {r S z : ℕ → ℝ}
  {e a N T x : ℝ}

def reading (L : ℕ → Row) (G : ℝ → ℝ) (H A : Dipole)
    (r S z : ℕ → ℝ) (j i : ℕ) : ℝ :=
  signal (L i) G H A (r i) (radius j (S i)) (z i)

theorem reading_zero :
    reading L G H A r S z 0 = measured L G H A r S z 1 := by
  ext i
  simp only [reading, signal, radius, measured, pow_zero, inv_one, one_mul]

theorem Holds.double (h : Holds L G H A r S z e a N T) (ha : 0 < a)
    (hx : Tendsto (measured L G H A r S z 1) atTop (𝓝 x)) :
    Tendsto (measured L G H A r S z 2) atTop (𝓝 ((2:ℝ)^(-e)*x)) := by
  rw [show (2:ℝ)^(-e)*x = (a*2^(-e))*x/a by field_simp]
  refine transfer ha (by positivity) hx ?_
  intro ε hε
  filter_upwards [h 0 ε hε] with i hh
  simpa only [measured,signal,radius,pow_zero,inv_one,one_mul,mul_sub,mul_assoc] using hh.step

theorem Holds.inward (h : Holds L G H A r S z e a N T) (ha : 0 < a)
    (hx : Tendsto (measured L G H A r S z 1) atTop (𝓝 x)) (j : ℕ) :
    Tendsto (reading L G H A r S z j) atTop (𝓝 (power e j*x)) := by
  induction j with
  | zero => simpa only [reading_zero,power,pow_zero,Real.one_rpow,one_mul] using hx
  | succ j ih =>
    have hm : 0 < (2:ℝ)^e := by positivity
    have he : power e (j+1)*x = a*(power e j*x)/(a*2^(-e)) := by
      rw [power_add, show power e 1 = 2^e by simp [power], Real.rpow_neg zero_lt_two.le]
      field_simp
    rw [he]
    refine transfer (by positivity) ha ih ?_
    intro ε hε
    filter_upwards [h (j+1) ε hε] with i hh
    have hu : 2*radius (j+1) (S i) = radius j (S i) := by simpa using mul_radius j 1 (S i)
    have hs := hh.step
    rw [hu, mul_sub, ← mul_assoc, abs_sub_comm] at hs
    simp only [reading]
    convert hs using 1
    congr 1
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
