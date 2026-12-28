module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction.Average

/-! Directional tests for a single unnormalized heat mark. All
three points stay mutually separated on the tested segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction

open Heat Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Reheat (profile)

variable {n N : ℕ} {B M c s R : ℝ} {d : Kernel.Position} {z : Point 2}

def ray (ρ : Point 2 → ℝ) (z : Point 2) (R : ℝ) : Family :=
  fun k x v => iteratedDeriv k (fun t => ρ (z + (R*t) • v)) x

def Finite (ρ : Point 2 → ℝ) (z : Point 2) (R : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ k ≤ n, ∀ x ∈ interval, ∀ v ∈ Ball.unit,
    ‖ray ρ z R k x v‖ ≤ B ∧ (k < n → DifferentiableAt ℝ (fun y => ray ρ z R k y v) x)

def Tests (E : SingleBond) (N : ℕ) (M : ℝ) : Prop :=
  ∀ n : ℕ, ∃ c D : ℝ, 0 < c ∧ 2*c < margin N ∧ 0 < D ∧
    ∀ᶠ s : ℝ in atTop, ∀ x : Table N s, ∀ z : Point 2, ‖z‖ ≤ N+3 →
      Finite (Insertion.pair E (x.left,x.right)) z (c*s) n (D * s ^ M)

theorem separated (hs : Far N s) (hc : 0 < c) (hc' : 2*c < margin N)
    (a : Table N s) (hz : ‖z‖ ≤ N+3) {x : ℝ} (hx : x ∈ interval)
    {v : Point 2} (hv : v ∈ Ball.unit) :
    z + (c*s*x) • v ∈ Sensor.off (a.left,a.right) := by
  have hpos := mul_pos hc hs.positive
  have hu : |x| ≤ 2 := abs_le.mpr ⟨(by norm_num : (-2:ℝ) ≤ -1).trans hx.1.le,hx.2.le⟩
  have hv' : ‖v‖ ≤ 1 := by simpa [Ball.unit] using hv
  apply (hs.separated a hz).off hs.positive hc'
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_mul,abs_of_pos hpos]
  exact (mul_le_of_le_one_right (by positivity) hv').trans
    ((mul_le_mul_of_nonneg_left hu hpos.le).trans_eq (by ring))

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {u : ℕ → ℕ}
    {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P} {E : SingleBond}

theorem Finite.bounds (hf : Finite (Insertion.pair E d) z R n B)
    (he : Insertion h E) (hg : Relative (profile P)) (hd : d.1 ≠ d.2)
    (ho : ∀ x ∈ interval, ∀ v ∈ Ball.unit, z + (R*x) • v ∈ Sensor.off d) :
    Bounds n B (ray (Insertion.pair E d) z R) := by
  refine ⟨fun x hx => ?_,fun k hk x hx v hv => (hf k hk x hx v hv).1,?_⟩
  · have hc : Continuous (fun v : Point 2 => ((0:ℝ),z + (R*x) • v)) := by fun_prop
    have hm := (he.sensor hd).continuous.comp hc.continuousOn
      (show MapsTo _ Ball.unit (Sensor.parameter d) from fun v hv => ⟨le_rfl,ho x hx v hv⟩)
    have hp : ContinuousOn (ray (Insertion.pair E d) z R 0 x) Ball.unit := by
      have hconst : ContinuousOn (fun _ : Point 2 => profile P
          (Critical.Interaction.radius (d.1-d.2))) Ball.unit := continuousOn_const
      refine (hconst.mul hm).congr ?_
      intro v hv
      simpa only [ray,iteratedDeriv_zero] using! he.recover hg hd (ho x hx v hv)
    exact hp.aestronglyMeasurable measurableSet_closedBall
  intro k hk x hx v hv
  have hi := ((hf k hk.le x hx v hv).2 hk).hasDerivAt
  simpa only [ray,iteratedDeriv_succ] using! hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction
