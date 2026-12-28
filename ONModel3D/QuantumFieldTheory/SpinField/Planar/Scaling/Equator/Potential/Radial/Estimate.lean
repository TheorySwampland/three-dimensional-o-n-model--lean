module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Fixed-angle lower bounds from the hard cutoff comparison with
a single shoulder, and the signed comparison at polygon angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

namespace Radial

/-- The measured fixed-arm difference on the local time window. -/
def armDifference (L : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (v t s : ℝ) :=
  L v (t + s) - X (t + s)

/-- Small-angle radial estimates on the original lattice. The hard
cut uses the sixteenth root arm. The reverse inequality need only
hold on polygon angles and for arms below the eighth power. -/
structure Estimate (L : ℝ → ℝ → ℝ) (X : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (b : ℕ → ℝ) (B : ℝ) : Prop where
  aperture : Aperture b B
  order : ∀ s, AntitoneOn (fun u => g u s) (Ioc 0 B)
  arm : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ t a, IntegrableOn (armDifference L X v t) (band a)
  radial : ∀ u ∈ Ioc 0 B, ∀ t a, IntegrableOn (fun s => g u (t + s)) (band a)
  hard : ∀ a, ∃ (D : ℝ) (u : ℕ → ℝ → ℝ),
    (∀ j s, 0 ≤ u j s) ∧
    (∀ m : ℕ, ∀ s, ∑ j ∈ Finset.range m, u j s ≤ D * (1 + Real.log ((m : ℝ) + 1))) ∧
    ∀ᶠ j in atTop, ∀ s,
      shortfall a (armDifference L X (b j ^ (1 / 16 : ℝ)) s)
        (fun r => g (b j) (s + r)) ≤ D * b j ^ (1 / 32 : ℝ) + 4 * u j s
  polygon : ∀ a, ∃ D : ℝ, ∀ᶠ k : ℕ in atTop, ∀ s v : ℝ,
    0 < v → v ≤ (Real.pi / k) ^ 8 →
      signed a (fun r => g (Real.pi / k) (s + r)) (armDifference L X v s) ≤
        D * Real.sqrt (Real.pi / k)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {δ : FieldLaw 2 → ℝ} {t : ℕ → ℝ}
  {T : Secant ν S p δ}
  {L g : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {b : ℕ → ℝ} {B D K H E : ℝ}

open Window (arm arm_tendsto)

theorem arm_mem (n : ℕ) : arm n ∈ Ioc (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))⟩

theorem row_eq (hlat : T.lattice = sample L X) (t : ℕ → ℝ) (n i : ℕ) :
    T.row t n i = armDifference L X (arm n) (t i) := by
  funext s
  rw [Secant.row, hlat, sample_spacing]
  rfl

/-- Enlarge the comparison arm first, while the aperture remains fixed.
The admissible lattice threshold can depend on the time window. -/
theorem Estimate.lower (h : Estimate L X g b B) (hlat : T.lattice = sample L X)
    (hL : Window.Pulse.Lattice L X D K H E) (ht : Tendsto t atTop atTop) :
    Lower T (g ∘ b) t := by
  refine ⟨fun j k hj u => h.order u (h.aperture.valid k) (h.aperture.valid j)
    (h.aperture.order hj), ?_, fun k i a => h.radial _ (h.aperture.valid k) _ _, ?_⟩
  · intro n a
    exact .of_forall fun i => (row_eq hlat t n i).symm ▸ h.arm _ (arm_mem n) (t i) a
  intro a
  obtain ⟨C, u, hu, hsum, hc⟩ := h.hard a
  have hpow (r : ℝ) (hr : 0 < r) : Tendsto (fun j => b j ^ r) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hr.ne'] using
      (h.aperture.small.mono_right nhdsWithin_le_nhds).rpow_const (.inr hr.le)
  refine ⟨fun j i => u j (t i), fun j => C * b j ^ (1 / 32 : ℝ),
    ⟨fun _ _ => hu _ _, C, fun m => .of_forall fun _ => hsum m _⟩, ?_, ?_⟩
  · simpa only [mul_zero] using (hpow (1 / 32) (by norm_num)).const_mul C
  intro n
  obtain ⟨R, hR⟩ := eventually_atTop.mp hL.order
  filter_upwards [hc, (hpow (1 / 16) (by norm_num)).eventually_le_const (arm_mem n).1]
    with j hj hsmall
  filter_upwards [ht.eventually_ge_atTop (R + a)] with i hi
  rw [row_eq hlat]
  have hp := Real.rpow_pos_of_pos (h.aperture.valid j).1 (1 / 16 : ℝ)
  have hf := h.radial _ (h.aperture.valid j) (t i) a
  refine (mono (h.arm _ (arm_mem n) _ _) hf
    (h.arm _ ⟨hp, hsmall.trans (arm_mem n).2⟩ _ _) hf ?_ (fun _ _ => le_rfl)).trans
    (hj (t i))
  intro s hs
  have htime : R ≤ t i + s := by linarith only [hi, hs.1]
  exact sub_le_sub ((hR _ htime).secant hp (arm_mem n).1 hsmall) le_rfl

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
