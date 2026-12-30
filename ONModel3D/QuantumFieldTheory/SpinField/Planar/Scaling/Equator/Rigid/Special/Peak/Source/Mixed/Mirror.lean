module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Pair
import Mathlib.Tactic.Linarith

/-! A transverse translation of the second scalar can be made before
the time reflection. The joint product then has exactly the real
inner product of the two physical plane readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open StatisticalMechanics
open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Thermal.Exclusion.Detection
open Mixing (borel bounded_square)
open Stiffness.Markov (lower integral_mirror_mul)
open CenterPlane (measurable_observed)
open Insertion (axisSite)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {w : Site} {p : ℕ}

theorem exchange (hY : WallFilter.Scalar Y) (hw : w 2 = 0)
    (p : ℕ) (σ : SpinConfiguration 2) :
    shift w Y (σ ∘ axisReflection 2 (2 * (p : ℤ))) = shift (axisSite p + w) Y σ := by
  let a : Fin 3 → Bool := fun i => decide (i ≠ 2)
  let τ := QFTInfra.LatticeMaximalCorrelation.translate (axisSite p + w) σ
  have he : QFTInfra.LatticeMaximalCorrelation.translate w (σ ∘ axisReflection 2 (2 * (p : ℤ))) =
      τ ∘ signedPermutation (Equiv.refl _) (Stress.direction ∘ a) := by
    funext x
    refine congrArg σ (funext fun i => ?_)
    by_cases hi : i = 2
    · subst i
      simp [axisReflection, signedPermutation, Stress.direction, a, hw, axisSite, sub_eq_add_neg]
    simp [axisReflection, signedPermutation, Stress.direction, a, axisSite, hi]
  change Y (QFTInfra.LatticeMaximalCorrelation.translate w _) = Y τ
  rw [he, hY.cubic]

theorem mirror_pair (hν : IsFreeBoundaryState betaChi ν)
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable (shift w Y))
    (hs : DependsOn X (box p : Set Site)) (ht : DependsOn (shift w Y) (box p : Set Site))
    (hY : WallFilter.Scalar Y) (hw : w 2 = 0) :
    Gap.pairing ν X (shift (axisSite p + w) Y) = ⟪borel p X,borel p (shift w Y)⟫_ℝ := by
  have hav {A : Observable} (h : DependsOn A (box p : Set Site)) :
      DependsOn A (lower 2 (p : ℤ)) := h.mono fun _ he => (Displacement.coord_le he 2).2
  rw [Gap.pairing, free_unique hν NonGaussian.Threshold.free_at_chi,
    Thermal.Dose.Transport.Physical.Sample.inner_borel hx hy]
  refine Eq.trans ?_ (integral_mirror_mul NonGaussian.Threshold.betaChi_pos
    Positive.Transfer.phase (bounded_square hy) (measurable_observed hy.1 (hav ht)).stronglyMeasurable
    (bounded_square hx) (measurable_observed hx.1 (hav hs)).stronglyMeasurable)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change X σ * shift (axisSite p + w) Y σ = _
  rw [mul_comm]
  exact congrArg (· * X σ) (exchange hY hw p σ).symm

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Peak.Wall.Width (Reading)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : Ultrafilter ℕ} {P : Fiber} {C : Frame P (u : Filter ℕ)}
    {j : P.E →ₗᵢ[ℝ] H} {N q : ℕ → ℕ} {s : ℝ} {x y : H}

theorem reading_pair {Z W : ℕ → Observable}
    (hx : Reading C N j Z s x) (hy : Reading C N j W s y)
    (hq : Tendsto (fun i => (q i : ℝ) / N i) u (𝓝 s)) :
    Tendsto (fun i => ⟪borel (q i) (Z i),borel (q i) (W i)⟫_ℝ)
      u (𝓝 (⟪x,y⟫_ℂ).re) := by
  obtain ⟨v, rfl, hv⟩ := hy
  have ha := Radial.Forecast.inner_plane hx hq v
  have hb := (hx.norm (fun z => j.norm_map z) hq).mul (hv q hq)
  rw [mul_zero] at hb
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hb)
  rw [Real.dist_eq, ← inner_sub_right, dist_comm, dist_eq_norm]
  exact abs_real_inner_le_norm ..


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
