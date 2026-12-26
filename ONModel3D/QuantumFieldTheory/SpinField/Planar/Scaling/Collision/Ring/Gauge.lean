module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Distance

/-! A shell uses the reciprocal of the actual two-point reading.
For estimates, each external leg can instead be charged a larger
monotone function. The mesh filter is fixed throughout a stack. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Critical.Interaction NonGaussian QFTInfra.Foundation Filter
open Harmonic.Spatial (point)
open scoped Topology

structure Gauge where
  net : Filter ℕ
  rate : ℝ → ℝ
  radial : ℝ → ℝ
  late : net ≤ atTop
  pos : ∀ {r : ℝ}, 0 < r → 0 < rate r
  positive : ∀ {r : ℝ}, 0 < r → 0 < radial r

def homogeneous (Δ : ℝ) : Gauge :=
  ⟨atTop, factor Δ, factor Δ, le_rfl, fun {_} => factor_pos Δ, fun {_} => factor_pos Δ⟩

def Gauge.kernel (Γ : Gauge) (x y : Point 2) := Γ.radial (radius (x-y))

def Gauge.shell (Γ : Gauge) (x e : Point 2) (r : ℝ) : Zone :=
  ⟨x + r • e, r/16, fun y => (Γ.kernel x y)⁻¹⟩

def Gauge.Comparable (Γ : Gauge) (r C : ℝ) : Prop :=
  ∀ {s : ℝ}, 0 < s → s ≤ 4*r → Γ.rate r ≤ C * Γ.radial s

structure Control (ν : State) (z : UnitFn) (Γ : Gauge) : Prop where
  free : IsFreeBoundaryState betaChi ν
  anti : ∀ {r t : ℝ}, 0 < r → r ≤ t → Γ.rate t ≤ Γ.rate r
  decrease : ∀ {r t : ℝ}, 0 < r → r ≤ t → Γ.radial t ≤ Γ.radial r
  dom : ∀ {r : ℝ}, 0 < r → Γ.radial r ≤ Γ.rate r
  quarter : ∀ {r : ℝ}, 0 < r → Γ.rate (r/4) ≤ 16 * Γ.rate r
  small : Tendsto Γ.rate (𝓝[>] 0) atTop
  record : ∀ {t : ℝ}, 0 < t → ∃ r : ℝ, 0 < r ∧ r ≤ t ∧ Γ.Comparable r 16
  continuous : ∀ {t : ℝ}, 0 < t → ContinuousAt Γ.radial t
  edge : ∀ {r : ℝ}, 0 < r → ∀ᶠ n in Γ.net, ∀ i j : Site, r ≤ dist (point n i) (point n j) →
    link ν z n i j ≤ 8 * Γ.rate r
  near : ∀ {x y : Point 2}, x ≠ y → ∀ {ε : ℝ}, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in Γ.net, ∀ i j : Site,
      dist (point n i) x ≤ δ → dist (point n j) y ≤ δ →
      |link ν z n i j - Γ.kernel x y| < ε
  row : ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → ∀ᶠ n in Γ.net,
    ∀ x : Point 2, ∀ i ∈ cube n x r, avg n x r (link ν z n i) ≤ R * Γ.rate r

variable {ν : State} {z : UnitFn} {Γ : Gauge} {r : ℝ}

theorem Control.sixteenth (h : Control ν z Γ) (hr : 0 < r) :
    Γ.rate (r/16) ≤ 256 * Γ.rate r := by
  rw [show r/16 = r/4/4 by ring]
  linarith only [h.quarter hr,h.quarter (by positivity : 0 < r/4)]

theorem Control.kernel_pos (Γ : Gauge) {x y : Point 2} (hx : x ≠ y) : 0 < Γ.kernel x y :=
  Γ.positive (radius_pos (sub_ne_zero.mpr hx))

theorem Control.singular (h : Control ν z Γ) : Tendsto Γ.radial (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨t,ht,hB⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (h.small.eventually (eventually_ge_atTop (16 * B)))).exists
  obtain ⟨r,hr,hrt,hc⟩ := h.record ht
  have hl := hB.trans ((h.anti hr hrt).trans (hc hr (by linarith only [hr])))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with s hs hsr
  exact (le_of_mul_le_mul_left hl (by norm_num : (0:ℝ)<16)).trans (h.decrease hs hsr.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
end
