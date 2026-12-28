module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart.Bad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Charge.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Charge.Result

/-! Split a weighted set using one prescribed dyadic translation.
No nesting of damaged sets at successive translations is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Bridge.Chain.Adaptive (axisStep axisStep_norm)
open Threshold (axial)
open Chart (bad bad_range)


abbrev window (k : ℕ) := box (3*2^k)

def sound (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival)
    (i : ℕ) (p : S.I → ℝ) (d : Site → ℝ) (x : Site) : ℝ :=
  if Bridge.response S.graph p (S.P x) (S.P (x + axisStep i)) < axial ν (2^i)/4
    then 0 else d x

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {k i : ℕ}
    {p : S.I → ℝ} {d : Site → ℝ} {x : Site} {n : ℝ}

theorem sound_le (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival)
    (i : ℕ) (p : S.I → ℝ) (hd : 0 ≤ d x) :
    0 ≤ sound ν S i p d x ∧ sound ν S i p d x ≤ d x := by
  unfold sound
  split
  · exact ⟨le_rfl,hd⟩
  exact ⟨hd,le_rfl⟩

theorem sound_pads (ho : S.o = 0) (hik : i ≤ k) (p : S.I → ℝ) (d : Site → ℝ) :
    Pads ν S k i (window k) p (sound ν S i p d) (fun x => x + axisStep i) := by
  constructor
  intro x hx hd
  refine ⟨(Chart.axis_frame ho hik hx).2,by rw [add_sub_cancel_left, axisStep_norm],?_⟩
  exact le_of_not_gt fun h => (by simp [sound,h] at hd)

theorem Pads.quota {D : Finset Site} {f : Site → Site}
    (h : Pads ν S k i D p d f) (n : ℝ) : Pads ν S k i D p (Volume.quota D n d) f := by
  unfold Volume.quota
  split
  · exact h
  constructor
  simp

theorem future_sound (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival)
    (i : ℕ) (a : S.I) {p : S.I → ℝ} (hp : 0 ≤ p) {D : Finset Site}
    (hd : ∀ x ∈ D, d x ≤ 1) :
    future S.graph D S.P a p d ≤ future S.graph D S.P a p (sound ν S i p d) +
      future S.graph D S.P a p (bad ν S i p) := by
  unfold future
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right
  · unfold sound bad
    split
    · simpa using hd x hx
    simp
  exact integral_nonneg_of_ae ((Bridge.Marked.law_bound S.graph a (S.P b) hp).mono
    fun _ h => sub_nonneg.mpr (h.2 _))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {a : Ω → S.I}
    {q : Ω → S.I → ℝ} {w : Ω → Site → ℝ} {D : Finset Site} {L N U : ℝ}

theorem Dominated.split (h : Dominated S.graph S.q S.a μ a q)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ D, w ω x ≤ 1)
    (hl : Paid μ (fun ω => Volume.future S.graph D S.P (a ω) (q ω)
      (sound ν S i (q ω) (w ω))) L)
    (hr : Paid μ (fun ω => Volume.future S.graph D S.P (a ω) (q ω) (bad ν S i (q ω))) N)
    (hu : L + N ≤ U) :
    Paid μ (fun ω => Volume.future S.graph D S.P (a ω) (q ω) (w ω)) U := by
  refine (hl.add hr).mono ?_ hu
  filter_upwards [hd,h.inside] with ω hω hp
  exact future_sound ν S i _ hp.1 hω

theorem Paid.sound (h : Paid μ (fun ω => weighted S D (a ω) (q ω) (w ω)) L)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ D, 0 ≤ w ω x) (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ) :
    Paid μ (fun ω => weighted S D (a ω) (q ω) (Volume.sound ν S i (q ω) (w ω))) L := by
  refine h.mono ?_ le_rfl
  filter_upwards [hd] with ω hω
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun x hx =>
    (sound_le ν S i (q ω) (hω x hx)).2) (entrance_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
