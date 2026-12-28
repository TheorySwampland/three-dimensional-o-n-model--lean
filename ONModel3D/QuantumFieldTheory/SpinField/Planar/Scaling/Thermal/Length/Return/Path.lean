module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Row

/-! Laws and estimates along a dyadic subsequence. The state is allowed
to depend on the mesh index. In particular both arguments of a link
and all links of a product use the same state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Filter NonGaussian QFTInfra.Foundation
open Collision (State UnitFn)
open Collision.Ring (Gauge spinUnit link cube avg reach)
open Harmonic.Spatial (unit point unit_pos)
open FirstZero.Return (Tail)
open scoped Topology

abbrev Path := ℕ → State

def lawAt (ν : Path) (S : LatticeFamily) (z : UnitFn) (n : ℕ) :=
  law (ν n) S z (Harmonic.Magnetic.mesh n)

structure Control (ν : Path) (z : UnitFn) (Γ : Gauge) : Prop where
  free : ∀ n, Active (ν n)
  anti : ∀ {r t : ℝ}, 0 < r → r ≤ t → Γ.rate t ≤ Γ.rate r
  decrease : ∀ {r t : ℝ}, 0 < r → r ≤ t → Γ.radial t ≤ Γ.radial r
  dom : ∀ {r : ℝ}, 0 < r → Γ.radial r ≤ Γ.rate r
  quarter : ∀ {r : ℝ}, 0 < r → Γ.rate (r/4) ≤ 16 * Γ.rate r
  small : Tendsto Γ.rate (𝓝[>] 0) atTop
  record : ∀ {t : ℝ}, 0 < t → ∃ r : ℝ, 0 < r ∧ r ≤ t ∧ Γ.Comparable r 16
  continuous : ∀ {t : ℝ}, 0 < t → ContinuousAt Γ.radial t
  edge : ∀ {r : ℝ}, 0 < r → ∀ᶠ n in Γ.net, ∀ i j : Site, r ≤ dist (point n i) (point n j) →
    link (ν n) z n i j ≤ 8 * Γ.rate r
  near : ∀ {x y : Point 2}, x ≠ y → ∀ {ε : ℝ}, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in Γ.net, ∀ i j : Site,
      dist (point n i) x ≤ δ → dist (point n j) y ≤ δ →
      |link (ν n) z n i j - Γ.kernel x y| < ε
  row : ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → ∀ᶠ n in Γ.net,
    ∀ x : Point 2, ∀ i ∈ cube n x r, avg n x r (link (ν n) z n i) ≤ R * Γ.rate r

def BoxBound (ν : Path) (z : UnitFn) (Γ : Gauge) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ᶠ n in Γ.net,
    unit n ^ 3 * spinUnit z n ^ 2 * boxSum (ν n) (reach n r) ≤ C * r ^ 3 * Γ.rate r

structure SeparatedBound (ν : Path) (z : UnitFn) (U : Tail) : Prop where
  free : ∀ n, Active (ν n)
  apart : ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in (U.val : Filter ℕ), ∀ x : Site, t ≤ unit n * (‖x‖ + 1) →
      spinUnit z n ^ 2 * twoPoint (ν n) x ≤ C

structure Realized (ν : Path) (S : LatticeFamily) (z : UnitFn) (μ : FieldLaw 2)
    (U : Tail) : Prop extends SeparatedBound ν z U where
  raw : IsRawField S
  limit : HasFieldLimit (U.val : Filter ℕ) (lawAt ν S z) μ

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {U : Tail} {Γ : Gauge}

theorem Control.separated (h : Control ν z Γ) (hu : (U.val : Filter ℕ) ≤ Γ.net) :
    SeparatedBound ν z U := by
  refine ⟨h.free,fun t ht => ⟨8 * Γ.rate (t/2),mul_pos (by norm_num)
    (Γ.pos (half_pos ht)),?_⟩⟩
  have hf := Harmonic.Spatial.unit_zero (tendsto_id.mono_left U.property)
  filter_upwards [(h.edge (half_pos ht)).filter_mono hu,hf.eventually_le_const (half_pos ht)]
    with n hn hunit x hx
  have hd : t/2 ≤ dist (point n x) (point n 0) := by
    rw [Harmonic.Spatial.point_dist,dist_zero_right,div_eq_inv_mul ‖x‖]
    change t/2 ≤ unit n * ‖x‖
    change unit n ≤ t/2 at hunit
    linarith only [hx,hunit]
  simpa only [link,sub_zero] using hn x 0 hd

theorem Realized.tendsto (h : Realized ν S z μ U) (f g : List RealTest) :
    Tendsto (fun j => Collision.moment (lawAt ν S z j) f g) (U.val : Filter ℕ)
      (𝓝 (Collision.moment μ f g)) :=
  Collision.tendsto_moment h.limit f g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
end
