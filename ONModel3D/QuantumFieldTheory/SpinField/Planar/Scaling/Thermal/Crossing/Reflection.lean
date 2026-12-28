module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Integral

/-! Cross the split four-point functions near the self-dual point.
Exchanging the first and third insertions fixes the alternating charge
pattern and exchanges the two other patterns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Spectrum

open Filter
open scoped Topology

/-- The undifferentiated normalized radial four-point functions. -/
def radial (ν : Spectrum) (Δ : ℝ) (z : ℝ × ℝ) (g : Sector) : ℝ :=
  amplitude ν Δ (0, 0) z g

/-- Crossing in independent real log-odds coordinates near the origin.
The even charge pattern is `S+A`, and `S-A` is carried into `T`.
The radial convergence and support conditions are kept separate. -/
def Reflects (ν : Spectrum) (Δ : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
    radial ν Δ z .singlet + radial ν Δ z .odd =
      radial ν Δ (-z) .singlet + radial ν Δ (-z) .odd ∧
    radial ν Δ z .singlet - radial ν Δ z .odd = radial ν Δ (-z) .charged

private theorem differentiate {f g f' g' : ℝ × ℝ → ℝ} {σ : ℝ} {i : Axis}
    (he : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), f z = σ * g (-z))
    (hf : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), HasDerivAt (fun t => f (z + i.step t)) (f' z) 0)
    (hg : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), HasDerivAt (fun t => g (z + i.step t)) (g' z) 0) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), f' z = -σ * g' (-z) := by
  have ht : Tendsto (fun z : ℝ × ℝ => -z) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ × ℝ))
  filter_upwards [he.eventually_nhds, hf, ht.eventually hg] with z hz hF hG
  have hd := (hG.comp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (by simp)).const_mul σ
  simp only [Function.comp_def, Pi.neg_apply, Axis.step_neg, mul_neg, mul_one, ← neg_mul] at hd
  apply hF.unique
  apply hd.congr_of_eventuallyEq
  filter_upwards [(i.along z).eventually hz] with t ht'
  simpa only [neg_add] using ht'

private def Parity (ν : Spectrum) (Δ : ℝ) (d : ℕ × ℕ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℝ × ℝ),
    amplitude ν Δ d z .singlet + amplitude ν Δ d z .odd =
      (-1) ^ (d.1 + d.2) * (amplitude ν Δ d (-z) .singlet + amplitude ν Δ d (-z) .odd) ∧
    amplitude ν Δ d z .singlet - amplitude ν Δ d z .odd =
      (-1) ^ (d.1 + d.2) * amplitude ν Δ d (-z) .charged

variable {ν : Spectrum} {Δ : ℝ}

private theorem Parity.step {d : ℕ × ℕ} (h : Parity ν Δ d)
    (hs : Supported ν) (hr : Room ν) (i : Axis) : Parity ν Δ (i.raise d) := by
  have hd := hr.amplitude_deriv hs Δ d i
  have hp := hd.mono fun _ h' => (h' .singlet).add (h' .odd)
  have hm := hd.mono fun _ h' => (h' .singlet).sub (h' .odd)
  have ht := hd.mono fun _ h' => h' .charged
  have he : (i.raise d).1 + (i.raise d).2 = d.1 + d.2 + 1 := by
    cases i <;> simp only [Axis.raise] <;> omega
  unfold Parity at *
  rw [he, pow_succ, mul_neg_one]
  exact (differentiate (i := i) (f := fun z => amplitude ν Δ d z .singlet +
    amplitude ν Δ d z .odd) (g := fun z => amplitude ν Δ d z .singlet + amplitude ν Δ d z .odd)
    (h.mono fun _ => And.left) hp hp).and
    (differentiate (i := i) (f := fun z => amplitude ν Δ d z .singlet - amplitude ν Δ d z .odd)
      (g := fun z => amplitude ν Δ d z .charged) (h.mono fun _ => And.right) hm ht)

private theorem Reflects.parity (h : Reflects ν Δ) (hs : Supported ν) (hr : Room ν)
    (a b : ℕ) : Parity ν Δ (a, b) := by
  induction b with
  | zero =>
    induction a with
    | zero => simpa only [Parity, Reflects, radial, zero_add, pow_zero, one_mul] using h
    | succ a ih => exact ih.step hs hr .first
  | succ b ih => exact ih.step hs hr .second

/-- The spectral derivative identities follow from local crossing and
radial convergence, including the exchanges of derivatives and integrals. -/
theorem Reflects.crosses (h : Reflects ν Δ) (hs : Supported ν) (hr : Room ν) :
    Crosses ν Δ where
  integrable a b _ hn := hr.mode_integrable hs Δ a b hn
  evenOrder a b _ hn hp := by
    have hh := (h.parity hs hr a b).self_of_nhds.2
    have he := Nat.even_iff.mpr hp
    simp only [neg_zero, he.neg_one_pow, one_mul] at hh
    rw [reading_eq_amplitude ν Δ hn, reading_eq_amplitude ν Δ hn,
      reading_eq_amplitude ν Δ hn, ← mul_sub, hh, sub_self]
  oddOrder a b _ hn hp := by
    obtain ⟨hh, ht⟩ := (h.parity hs hr a b).self_of_nhds
    have ho := Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp hp)
    simp only [neg_zero, ho.neg_one_pow, neg_one_mul] at hh ht
    rw [reading_eq_amplitude ν Δ hn, reading_eq_amplitude ν Δ hn,
      reading_eq_amplitude ν Δ hn, ← mul_add, ← mul_sub, ht, mul_neg, neg_add_cancel]
    exact ⟨mul_eq_zero_of_right _ (by linarith), rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Spectrum
