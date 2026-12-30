module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Surface
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Rigid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
import Mathlib.Tactic.Linarith

/-! On a physical surface the two outer disk conditions are compatible.
The vacuum orbit of a smaller off-center disk is already dense. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow conjugate mem_conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Radial (Strong moved smooth near)
open Real (exp log)
open scoped Topology ContDiff

section Geometry

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {x y : H} {s t r b : ℝ}

open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_local)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open Axis.Dilation (Space)
open Thermal.Dose.Transport.Physical (disc disk clock)

variable [CompleteSpace H] {G : Ground H} {T : Translation H} {W : ℝ → Motion H}

theorem near_disk (G : Ground H) (b : ℝ) : G.net.alg (near b) = disk G b := by
  unfold disk
  congr 1
  ext q
  simp only [near,Axis.Dilation.core,mem_ofPred_eq,add_comm]

omit [CompleteSpace H] in
theorem time_clock (T : Translation H) : Radial.time (Radial.travel T) = (clock T).atTime := by
  funext t
  apply LinearIsometryEquiv.ext
  intro y
  change T.op (t • Axis.Dilation.unit + UniqueCFT.Geometry.Pulse.plane 0) y =
    T.op (t • Axis.Dilation.unit) y
  rw [show UniqueCFT.Geometry.Pulse.plane 0 = 0 by simp [UniqueCFT.Geometry.Pulse.plane],add_zero]

theorem moved_near (w : Space G T W) (h : r+|t| ≤ b) :
    conjugate (Radial.time (Radial.travel T) t) (G.net.alg (near r)) ≤ G.net.alg (near b) := by
  intro A hA
  have he := mem_conjugate.mp hA
  have hf (q) (hq : q ∈ near r) : q + Radial.place (t,0) ∈ near b := by
    rw [near,mem_ofPred_eq,Radial.time_place,Radial.position_place,add_zero]
    change |UniqueCFT.Geometry.Pulse.time q| + ‖UniqueCFT.Geometry.Pulse.position q‖ < r at hq
    linarith only [h,hq,abs_add_le (UniqueCFT.Geometry.Pulse.time q) t]
  have hc := Radial.space_move w (t,0) hf he
  exact (show (Radial.travel T (t,0)).conjStarAlgEquiv
    ((Radial.travel T (t,0)).conjStarAlgEquiv.symm A) = A from
    StarAlgEquiv.apply_symm_apply _ _) ▸ hc

private theorem dense {M : Set ℂ → VonNeumannAlgebra H} (hv : V⁻¹ = V)
    (ho : conjugate V (G.net.alg (near 2)) = (G.net.alg (near (2:ℝ)⁻¹)).commutant)
    (hd : ∀ b, M (disc b) = G.net.alg (near b))
    (he : ∀ D, IsOpen D → planeNet G.net D = M D)
    (hc : ∀ D, IsOpen D → D.Nonempty → Cyclic (M D) G.vacuum) :
    Dense {x | ∃ A, Placed G V 2 A ∧ A G.vacuum = x} := by
  let D : Set ℂ := Metric.ball 1 (1/4)
  have hD : IsOpen D := Metric.isOpen_ball
  have hl (z : ℂ) (hz : z ∈ D) : 1/2 < ‖z‖ ∧ ‖z‖ < 2 := by
    change dist z 1 < 1/4 at hz
    rw [dist_eq_norm] at hz
    have hu := norm_sub_norm_le z 1
    have hu' := norm_sub_norm_le (1:ℂ) z
    rw [norm_sub_rev] at hu'
    rw [norm_one] at hu hu'
    constructor <;> linarith
  have hsub : D ⊆ disc 2 := by
    intro z hz
    rw [disc,Metric.mem_ball,dist_zero_right]
    exact (hl z hz).2
  have hdis : Disjoint D (disc (2:ℝ)⁻¹) := disjoint_left.mpr fun z hz he => by
    rw [disc,Metric.mem_ball,dist_zero_right] at he
    linarith only [he,(hl z hz).1]
  have ha := planeNet_local G.net G.locality hdis
  rw [he D hD,he (disc (2:ℝ)⁻¹) Metric.isOpen_ball,hd] at ha
  have hb : M D ≤ G.net.alg (near 2) := by
    rw [← hd,← he D hD,← he (disc 2) Metric.isOpen_ball]
    exact UniqueCFT.Entropy.Pulse.planeNet_monotone _ hsub
  intro x
  refine closure_mono ?_ (hc D hD (Metric.nonempty_ball.mpr (by norm_num)) x)
  rintro _ ⟨A,rfl⟩
  refine ⟨A,⟨hb A.property,?_⟩,rfl⟩
  have hm : (A : H →L[ℂ] H) ∈ conjugate V (G.net.alg (near 2)) := by
    rw [ho]
    exact ha A.property
  rw [mem_conjugate] at hm
  change (V⁻¹).conjStarAlgEquiv A ∈ _ at hm
  rwa [hv] at hm

end Geometry

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Light.Plane (nested_le Hilbert localNet origin)
open Axis.Dilation (Reality.plane Reality.plane_time)
open Planar.Recovery.Plane (Realization)
open Thermal.Dose.Transport.Physical
open Radial (time travel travel_shift)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X
      (fun i => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S (probeUnit ν S p) (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (d : Mesh.Surface r hν hS ha hl hn hu hW ht he)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "Ω" => origin hν v₀ τ
local notation "M" => localNet hν v₀ τ
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "Θ" => Axis.Dilation.Reality.plane hν v₀ τ

local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hW τ
local notation "L" => scaling d.speed
local notation "Z" => inverse (inversion d.speed) Θ L 0
local notation "U₀" => time (travel T)

theorem physical : Region G U₀ Z L := by
  have hd (b) : M (disc b) = (G).net.alg (near b) :=
    (disc_disk hν hS ha hl hn hu hW ht he b).trans (near_disk _ _).symm
  have hf (s) : U₀ s (G).vacuum = (G).vacuum := Radial.space_fixed d.space s
  have hrev (s : ℝ) (x) : (Θ).act (clock T s x) = clock T (-s) ((Θ).act x) := by
    have heq (t : ℝ) (x) : clock T t x = Light.Plane.time hν v₀ τ t x :=
      (DFunLike.congr_fun (Radial.plane_continues hν hW τ t) x).symm
    rw [heq,heq,Axis.Dilation.Reality.plane_time]
  have hh := (cones d.speed d.space).exchanges d.stage.fixed (fun _ => d.space.fixed _)
    (disk_standard d.speed one_pos) (Thermal.Dose.Transport.Physical.middle_disk d.speed d.space)
  have rel : Relations U₀ Z L := by
    rw [time_clock]
    exact relations d.stage (by rw [← time_clock]; exact (travel_shift T).time_strong) hrev hh
  have hout (b : ℝ) (hb : 0 < b) :
      conjugate Z ((G).net.alg (near b)) = ((G).net.alg (near b⁻¹)).commutant := by
    rw [← hd,← hd]
    exact exterior d.stage hb
  refine ⟨rel,hf,d.stage.fixed,?_,fun h => moved_near d.space h,?_,hout,?_⟩
  · change Z Ω = Ω
    rw [inverse_zero,d.stage.real _ d.stage.vacuum,d.stage.fixed_flip]
  · intro s b hb
    rw [← hd,← hd]
    exact d.stage.dilate s b hb
  have hg := Axis.Trace.actual_grid hν hS ha hl hn hu hW ht he
  exact dense rel.inverted (hout 2 two_pos) hd (fun _ ho => hg.plane ho) hg.cyclic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
