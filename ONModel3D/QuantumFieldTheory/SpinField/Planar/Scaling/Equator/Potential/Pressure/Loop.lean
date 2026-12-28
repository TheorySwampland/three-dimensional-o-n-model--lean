module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pressure.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pressure.Shift
import Mathlib.Tactic.Linarith

/-! Assemble the two contacts retaining the signed isolated-shoulder
correction while cancelling the separate disk terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Pressure

variable {X : Type*} [TopologicalSpace X] {K : Set X} {P : X}
  {E : Experiment K} {T : ℝ} {n : ℕ} {b : ℕ → ℝ}
  {V : ℕ → ℝ → ℝ → ℝ} {t : ℕ → ℝ} {A : Shoulder} {v : ℝ → ℝ}

/-- Fixed-test loop before substituting the equal-sign force. The
three disk terms are taken at radii r, κ r and (κ+2) r. No convergence
of any individual disk term is required. -/
structure Loop (H : Pressure E P T n) (A : Shoulder) (V : ℕ → ℝ → ℝ → ℝ)
    (b t : ℕ → ℝ) (v : ℝ → ℝ) where
  base : ℕ → ℝ
  near : ℕ → ℝ
  far : ℕ → ℝ
  opposite : ℕ × ℕ → ℝ
  same : ℕ × ℕ → ℝ
  single : ℝ × ℕ × ℕ → ℝ
  angular : ∀ᶠ z in angles, IntervalIntegrable (front A V t z) volume 0 T ∧
    tested (front A V t z) T n = (base z.2 + near z.2) / 2 + opposite z
  force : Tendsto (fun z => same z - ((far z.2 - base z.2) / 2 - tested (stretch A v) T n))
    angles (𝓝 0)
  isolated : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    Tendsto (fun z => single (r, z) + A.delay.coefficient * tested v T n) angles (𝓝 0)
  join : ∃ (B : ℝ) (e : ℝ × ℕ × ℕ → ℝ),
    (∀ᶠ r in 𝓝[>] (0 : ℝ), Tendsto (fun z => e (r, z)) angles (𝓝 0)) ∧
    ∀ᶠ z in contacts, |H.read b z -
      ((near z.2.2 + far z.2.2) / 2 + opposite z.2 - same z.2 + single z)| ≤ B * z.1 + e z

variable {H : Pressure E P T n}

theorem Loop.error (L : Loop H A V b t v) (hv : ∀ a b, IntervalIntegrable v volume a b) :
    ∃ (B : ℝ) (e : ℝ × ℕ × ℕ → ℝ),
      (∀ᶠ r in 𝓝[>] (0 : ℝ), Tendsto (fun z => e (r, z)) angles (𝓝 0)) ∧
      ∀ᶠ z in contacts, |H.read b z - tested (A.motion V t v z.2) T n| ≤ B * z.1 + e z := by
  obtain ⟨B, e, he, hj⟩ := L.join
  let ξ (z : ℕ × ℕ) := L.same z -
    ((L.far z.2 - L.base z.2) / 2 - tested (stretch A v) T n)
  let η z := L.single z + A.delay.coefficient * tested v T n
  refine ⟨B, fun z => e z + |ξ z.2| + |η z|, ?_, ?_⟩
  · filter_upwards [he, L.isolated] with r hr hs
    simpa only [ξ, η, abs_zero, add_zero] using ((hr.add L.force.abs).add hs.abs)
  · have ha : ∀ᶠ z : ℝ × ℕ × ℕ in contacts, IntervalIntegrable (front A V t z.2) volume 0 T ∧
        tested (front A V t z.2) T n = (L.base z.2.2 + L.near z.2.2) / 2 + L.opposite z.2 :=
      (tendsto_snd.mono_left curry_le_prod).eventually L.angular
    filter_upwards [hj, ha] with z hz ht
    rw [split A hv ht.1, ht.2]
    have h₁ := neg_abs_le (ξ z.2)
    have h₂ := le_abs_self (ξ z.2)
    have h₃ := neg_abs_le (η z)
    have h₄ := le_abs_self (η z)
    unfold ξ η at *
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hz).1, h₂, h₃],
      by linarith only [(abs_le.mp hz).2, h₁, h₄]⟩

theorem agreement_of_loop (hv : ∀ a b, IntervalIntegrable v volume a b)
    (h : ∀ T > 0, ∀ n, ∃ H : Pressure E P T n, Nonempty (Loop H A V b t v)) :
    Agreement E A V b t P v := by
  intro T hT n
  obtain ⟨H, ⟨L⟩⟩ := h T hT n
  exact ⟨H, L.error hv⟩

end Pressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
