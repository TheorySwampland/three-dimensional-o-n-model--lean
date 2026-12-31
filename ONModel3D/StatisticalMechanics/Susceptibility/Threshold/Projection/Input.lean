module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Relative
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.History
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Input
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Width
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.High

/-! Convert one dyadic history into the full input for compactness.
The price of the initial measurement may grow with the row, as for
the signed remainder. Neither a pointwise bound nor any translation
differences of the initial measurement are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open Filter QuantumFieldTheory.SpinField Synchronous
open Planar.Scaling.Thermal
open NonGaussian (betaChi)
open Bond (width)
open Bond.Single.History.Moment (DX)
open Heated.Rigid.Truncate (high)

variable {ν : State} {p : Ultrafilter ℕ} {s n u : ℕ → ℕ} {X : ℕ → Reading}
    {c C M ρ : ℝ}

theorem record_input (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 95/32)
    (hc : 0 < c) (hC : 0 < C) (hM : 0 < M)
    (hs : Tendsto s (p : Filter ℕ) atTop) (hn : Tendsto n (p : Filter ℕ) atTop)
    (hu : ∀ᶠ i in p, u i = mesh s n i)
    (hh : ∀ᶠ i in p, Orbit.History (dyadic ν s X i) 0 (n i) ((2:ℝ)^ρ) c C)
    (hx : ∀ᶠ i in p, DependsOn (X i) (box (s i) : Set Site))
    (hi : ∀ᶠ i in p, high betaChi 128 (X i) (s i) ≤
      M * (((2:ℝ)^ρ)^(n i) * dyadic ν s X i (n i))) :
    Compact.Input ν p u s X ρ ((2:ℝ)^ρ*C) := by
  have hrow : Detect.Row betaChi ν :=
    ⟨⟨half_le_self NonGaussian.Threshold.betaChi_pos.le,le_rfl⟩,
      free_unique hν NonGaussian.Threshold.free_at_chi⟩
  have hsmall (L : ℕ) : ∀ᶠ i in p, L*s i ≤ u i := by
    filter_upwards [mesh_small s hn L,hu] with i h h'
    rwa [h']
  have hpos : ∀ᶠ i in p, 0 < DX ν (X i) (width 1 (u i)) := by
    filter_upwards [hh,hu] with i h h'
    rw [h',← D_eq_DX hν]
    exact record_positive hc h
  refine ⟨by positivity,hs,hsmall,hx,hpos,?_,Compact.approximate_of_high hν hs hsmall hx hpos ?_⟩
  · intro a ha ha'
    filter_upwards [relative hρ hc hs hn hh a ha ha',hu] with i h h'
    rwa [h',← D_eq_DX hν,← D_eq_DX hν]
  let K := max M ((2:ℝ)^ρ*C)
  have hK : 0 < K := hM.trans_le (le_max_left ..)
  have nonneg (i : ℕ) : 0 ≤ (mesh s n i:ℝ)^ρ * D ν (X i) (width 1 (mesh s n i)) :=
    mul_nonneg (by positivity) (norm_nonneg _)
  have ht := Transfer.width_bound hrow hρ hρ' hK hs hsmall hx
  suffices hm : ∀ t : Critical.Spacing, t.val ≤ 1 → ∃ A > (0:ℝ), ∀ᶠ i in p,
      high betaChi 6 (X i) (⌊t.val * (u i:ℝ)⌋₊/64) ≤ A * D ν (X i) (width 1 (u i)) by
    intro t h
    obtain ⟨A,hA,ha⟩ := hm t h
    refine ⟨A,hA,?_⟩
    filter_upwards [ha] with i hp
    rw [← D_eq_DX hν]
    exact hp
  apply ht
  · filter_upwards [hi,hu] with i h h'
    rw [h']
    exact (initial_price hρ hM.le h).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (nonneg i))
  filter_upwards [hh,hu,hs.eventually_gt_atTop 0] with i h h' hp
  rw [h']
  intro x hl hr
  exact (history_price hρ hC.le hp h x hl hr).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (nonneg i))

theorem bounded_input (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 95/32)
    (hc : 0 < c) (hC : 0 < C) (hM : 0 < M)
    (hs : Tendsto s (p : Filter ℕ) atTop) (hn : Tendsto n (p : Filter ℕ) atTop)
    (hu : ∀ᶠ i in p, u i = mesh s n i)
    (hh : ∀ᶠ i in p, Orbit.History (dyadic ν s X i) 0 (n i) ((2:ℝ)^ρ) c C)
    (hx : ∀ᶠ i in p, DependsOn (X i) (box (s i) : Set Site))
    (hi : ∀ᶠ i in p, high betaChi 128 (X i) (s i) ≤ M) :
    Compact.Input ν p u s X ρ ((2:ℝ)^ρ*C) := by
  apply record_input hν hρ hρ' hc hC (div_pos hM hc) hs hn hu hh hx
  filter_upwards [hh,hi] with i h h'
  refine h'.trans ?_
  exact (div_mul_cancel₀ M hc.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left h.start (div_nonneg hM.le hc.le))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
