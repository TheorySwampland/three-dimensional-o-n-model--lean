module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Slice
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Typical
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Fluctuation
public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Result
import Mathlib.Tactic

/-! Fixed-slice events of small probability on the finite prism have vanishing probability in the infinite-time vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory
open Direction (layerMean)
open Stationary (law)

variable {μ ε : ℝ}

theorem vacuum_le_periodic (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r)
    {n : ℕ} [NeZero n] (hn : n = r * L.val) {A : Set (Layer N L)} (hA : MeasurableSet A) :
    (law N L β).real A ≤ theta N L β r *
      (Periodic.law N L β n).real (Periodic.slice 0 ⁻¹' A) := by
  have h := slice_le hβ hL hr hA
  rw [← Periodic.event_opposite hβ hL hr hn (measurable_fst hA)] at h
  exact h

theorem Pressure.vacuum_decay (hp : Pressure N β ρ p c) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    {A : (L : ℕ+) → Set (Layer N L)} (hA : ∀ L, MeasurableSet (A L))
    (h : Tendsto (fun L : ℕ+ => (L.val : ℝ)^d N *
      (Periodic.law N L β (2 * L.val)).real (Periodic.slice 0 ⁻¹' A L)) widths (𝓝 0)) :
    Tendsto (fun L => (law N L β).real (A L)) widths (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := hp.theta_le hβ hρ
  have hu := h.const_mul K
  rw [mul_zero] at hu
  refine squeeze_zero' (.of_forall (fun _ => measureReal_nonneg)) ?_ hu
  filter_upwards [hK 2 (by decide), even] with L h₀ hL
  rw [← mul_assoc]
  exact (vacuum_le_periodic hβ hL (r := 2) (by decide) rfl (hA L)).trans
    (mul_le_mul_of_nonneg_right h₀ measureReal_nonneg)

theorem Pressure.radius_of_slice (hp : Pressure N β ρ p c) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun L : ℕ+ => (L.val : ℝ)^d N *
      (Periodic.law N L β (2 * L.val)).real
        {σ | ε ≤ |‖layerMean (Periodic.slice 0 σ)‖ - μ|}) widths (𝓝 0)) :
    Tendsto (fun L => ∫ s, (‖layerMean s‖ - μ)^2 ∂law N L β) widths (𝓝 0) :=
  radius_of_deviation fun ε he => hp.vacuum_decay hβ hρ
    (fun L => measurable_deviation N L μ ε) (h ε he)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
