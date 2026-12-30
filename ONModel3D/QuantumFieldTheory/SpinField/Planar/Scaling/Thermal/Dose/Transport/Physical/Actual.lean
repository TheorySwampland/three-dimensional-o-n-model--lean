module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Conjugation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Rigid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Antiunitary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Semigroup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Real

/-! The physical space of every realizing grid is a stage. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Rigid.Special
open Equator.Rigid.Special.Axis.Dilation (Space Speed core unit Reality.plane)
open Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Diamond.Domain
open UniqueCFT.Entropy.Pressure (heat)
open scoped Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The heat is determined by the real unitary group. -/
private theorem heat_unique {A B : TubeAxis E} (h : ∀ (t : ℝ) x, A.act t x = B.act t x) {a : ℝ} (ha : 0 ≤ a) (x : E) :
    heat A a x = heat B a x := by
  refine ext_inner_left ℂ fun y => ?_
  exact (coefficient A y x).unique (coefficient B y x) (fun t => by rw [h]) (by simpa using ha)

/-- A conjugation of the unit disk that fixes the vacuum commutes with its modular conjugation. -/
private theorem mirror_commute [CompleteSpace E] {M : VonNeumannAlgebra E} {Ω : E} (h : StandardAt M Ω)
    {C : Conjugation E} (hC : C.act Ω = Ω) (hM : C.image M = M) (x : E) :
    C.act ((mirror h).act x) = (mirror h).act (C.act x) := by
  refine polar_image C (S := standard h.1 h.2) (T := standard h.1 h.2) (fun y => ?_) x
  have h₁ := space_iff C hC M y
  rw [hM] at h₁
  exact h₁

/-- The spacetime development of a disk around the origin. -/
private theorem develop_disc (ρ : ℝ) : UniqueCFT.Geometry.Pulse.develop (disc ρ) = core ρ := by
  ext q
  let z := UniqueCFT.Geometry.Pulse.position q
  let s := |UniqueCFT.Geometry.Pulse.time q|
  have hs : 0 ≤ s := abs_nonneg _
  change Metric.closedBall z s ⊆ Metric.ball 0 ρ ↔ ‖z‖ + s < ρ
  constructor
  · intro h
    by_cases hz : z = 0
    · have h₁ : ((s : ℝ) : ℂ) ∈ Metric.closedBall z s := by
        rw [mem_closedBall_iff_norm, hz, sub_zero, Complex.norm_real, Real.norm_of_nonneg hs]
      have h₂ := mem_ball_zero_iff.mp (h h₁)
      rwa [Complex.norm_real, Real.norm_of_nonneg hs, ← zero_add s, ← norm_zero (E := ℂ), ← hz] at h₂
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have h₁ : z + ((s / ‖z‖ : ℝ) : ℂ) * z ∈ Metric.closedBall z s := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hs hn.le), div_mul_cancel₀ _ hn.ne']
      have h₂ := mem_ball_zero_iff.mp (h h₁)
      have h₃ : z + ((s / ‖z‖ : ℝ) : ℂ) * z = ((1 + s / ‖z‖ : ℝ) : ℂ) * z := by push_cast; ring
      rwa [h₃, norm_mul, Complex.norm_real, Real.norm_of_nonneg (add_nonneg zero_le_one (div_nonneg hs hn.le)),
        add_mul, one_mul, div_mul_cancel₀ _ hn.ne'] at h₂
  · intro h w hw
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' w z
    have h₁ := mem_closedBall_iff_norm.mp hw
    linarith

end General

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net (Light.Plane.realize hν v₀ τ) N J
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hW τ
local notation "Θ" => Reality.plane hν v₀ τ

/-- The algebra of a disk of the plane is the algebra of its double cone. -/
theorem disc_disk (b : ℝ) : N (disc b) = disk G b := by
  have ho : IsOpen (disc b) := Metric.isOpen_ball
  have g := Equator.Rigid.Special.Axis.Trace.actual_grid hν hS ha hl hn hu hW ht he
  rw [disk, ← develop_disc, ← UniqueCFT.Entropy.Pulse.planeNet_open _ ho]
  exact (g.plane ho).symm

/-- The heat of the unit of time is the heat of the lattice plane. -/
theorem heat_time {V : ℝ → Motion (Hilbert hν v₀ τ)} (S₀ : Space G T V) {b : ℝ} (hb : 0 ≤ b) (x) :
    heat S₀.clock b x = Light.Plane.time hν v₀ τ ((b : ℂ) * Complex.I) x := by
  refine (heat_unique (B := Lower.Surface.clockAxis hν v₀ τ) (fun s y => ?_) hb x).trans ?_
  · rw [S₀.clock_continues]
    change (T).op (s • unit) y = Light.Plane.time hν v₀ τ s y
    have hp : s • unit = Lower.Surface.slice s 0 := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp [unit, Lower.Surface.slice, UniqueCFT.Geometry.Wedge.ofSpaceTime]
    rw [hp]
    exact DFunLike.congr_fun (Planar.Recovery.Plane.Cone.Physical.translation_time hν hW τ s) y
  · rfl

omit [IsProbabilityMeasure ρ] in
/-- Nonnegative vectors are real. -/
theorem upper_real {x : Hilbert hν v₀ τ} (hx : x ∈ upper hν hW τ) : (Θ).act x = x := by
  obtain ⟨ξ, hξ, he⟩ := cone_section hu hx
  refine (Light.Plane.toWhole hν hW τ).injective ?_
  rw [Axis.Purity.toWhole_real, ← he, Axis.Dilation.Reality.limit_vector]
  congr 1
  refine Subtype.ext (funext fun i => Subtype.ext (Lp.ext ?_))
  filter_upwards [hξ i, Axis.Dilation.Reality.square_ae ν.toMeasure (ξ.val i).val] with y h₁ h₂
  refine h₂.trans ?_
  exact Complex.conj_eq_iff_im.mpr h₁.2

include r in
/-- The physical space of a realizing grid with its disks, dilation, heat and cone. -/
theorem physical_stage (K : UniqueCFT.Modular.Inclusion.Kinematics G) {V : ℝ → Motion (Hilbert hν v₀ τ)}
    (S₀ : Space G T V) (h : Speed G T) :
    Stage N D₀ (upper hν hW τ) Ω (inversion h) Θ (scaling h) (heat S₀.clock) := by
  have hd := disc_disk hν hS ha hl hn hu hW ht he
  have hΘ (b : ℝ) : (Θ).image (N (disc b)) = N (disc b) := Axis.Dilation.Reality.plane_net hν v₀ τ _
  have hΩ : (Θ).act Ω = Ω := Axis.Dilation.Reality.plane_origin hν v₀ τ
  refine {
    round := round r hν hS ha hl hn hu hW ht he
    heats := Physical.heats h S₀
    vacuum := upper_origin hν hW τ
    fixed := fun t => unitary_vacuum _ _ t
    fixed_flip := modularConjugation_vacuum _ _
    dilate := fun t b _ => by rw [hd, hd]; exact disk_dilate h S₀ t b
    inside := by rw [hd]; exact conjugation_image (disk_standard h one_pos).1 (disk_standard h one_pos).2
    past := fun b _ => hΘ b
    commute_flip := mirror_commute (disk_standard h one_pos) hΩ (by rw [← hd]; exact hΘ 1)
    commute_scale := fun t x => Axis.Dilation.physical_conjugate hν hS ha hl hn hu hW ht he K h t x
    real := fun x hx => upper_real hν hu hW ht hx
    heat := fun b hb x hx => ?_
    rigid := fun w hw hd' => rigid h S₀ hw fun b hb => by rw [← hd]; exact hd' b hb }
  rcases hb.eq_or_lt with rfl | hb'
  · rwa [(Physical.heats h S₀).zero]
  · rw [heat_time hν hS ha hl hn hu hW ht he S₀ hb]
    exact upper_heat hν hW τ hu hb' hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
