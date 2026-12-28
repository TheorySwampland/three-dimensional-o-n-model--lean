module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Point.Limit

/-! A single heated continuum field at all positive magnifications.
The point approximation is uniform in the magnification. The lattice
threshold in its proof may still depend on that magnification. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Stress (position)
open FirstZero.Ball (RealWord)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

open Infrared (zoom)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
variable {G : ℝ → ℝ} {η c C : ℝ}

/-- Testing the first component at any two probability bumps, before
letting either physical scale escape. -/
def Tests (P : FieldLaw 2) (G : ℝ → ℝ) : Prop :=
  ∀ t > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ s > (0 : ℝ), ∀ f : Fin 2 → RealTest,
      (∀ i, IsUnitBumpAt (f i) (![0, Pi.single 0 t] i) δ) →
      dist (G (t * s) / G s / 2) (RealWord (zoom P G s) (fun _ => 0) f) ≤ ε

/-- The bounds at every magnification use two constants fixed for the
entire orbit, before passing to any of its endpoints. -/
structure Orbit (P : FieldLaw 2) (G : ℝ → ℝ) (η : ℝ) : Prop where
  strict : Strict G η
  bound : ∃ d D : ℝ, ∀ s > (0 : ℝ), Lower (zoom P G s) d ∧ Upper (zoom P G s) D
  tests : Tests P G

theorem orbit_of_limit (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G) (hp : Strict G η)
    (hg : Growth η c C) (hc : 0 < c) : Orbit P G η := by
  obtain ⟨D, hD, hb⟩ := zoom_bound h hT hq hz hl hg hp.gap hc
  refine ⟨hp, ⟨_, D, fun s hs => ⟨zoom_lower hS h hT hq hl hs (hp.positive s hs),
    upper_of_box hS (zoom_limit hS h hs (hp.positive s hs)) hD (hb s hs (hp.positive s hs))⟩⟩, ?_⟩
  intro t ht ε hε
  have hx : (Pi.single 0 t : Point 2) ≠ 0 := fun he =>
    ht.ne' (by simpa using congrFun he 0)
  obtain ⟨δ, hδ, hw⟩ := moving_close hD hx hε
  refine ⟨δ, hδ, fun s hs f hf => ?_⟩
  have hs' := hp.positive s hs
  have ha := zoomMesh_vanishing (vanishing_reciprocal h.strict h.pos) hs
  have hy := position_axis (y := fun i => ⌊t * s * (u i : ℝ)⌋₊)
    (zoom_floor h.pos h.strict.tendsto_atTop hs ht)
  have hh := hw hS ha (hb s hs hs') (zoom_limit hS h hs hs') hy f hf
  exact le_of_tendsto (((zoom_axis h hl hs hs' ht).div_const 2).dist tendsto_const_nhds)
    (hh.mono fun _ hh => hh.le)

/-- The point ratio has a limit on every sequence on which the
magnified fields have a joint limit. Both are read from the same law. -/
theorem Tests.ratio_limit (h : Tests P G) {s : ℕ → ℝ} (hs : ∀ᶠ i in atTop, 0 < s i)
    (hl : HasFieldLimit atTop (fun i => zoom P G (s i)) Q) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => G (t * s i) / G (s i)) atTop (𝓝 (profile Q t)) := by
  refine (limit_of_bumps (P := Q) (X := Pi.single 0 t)
    (v := fun i => G (t * s i) / G (s i)) ?_).1
  intro ε hε
  obtain ⟨δ, hδ, hf⟩ := h t ht _ (half_pos hε)
  refine ⟨δ, hδ, fun f hu => ?_⟩
  have hw : Tendsto (fun i => RealWord (zoom P G (s i)) (fun _ => 0) f) atTop
      (𝓝 (RealWord Q (fun _ => 0) f)) := (hl.2 2 (fun i => componentTest 0 (f i))).2.2
  filter_upwards [hs, Metric.tendsto_nhds.mp hw _ (half_pos hε)] with i hi hi'
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt (hf _ hi f hu) hi').trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
