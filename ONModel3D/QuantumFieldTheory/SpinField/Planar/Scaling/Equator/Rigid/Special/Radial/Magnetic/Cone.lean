module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Germ
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical net contains the clipped plane traces in a fixed
double cone. The cone can be chosen independently of the truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic

open Critical Filter MeasureTheory StatisticalMechanics NonGaussian
open Axis.Purity.Insert (Grid Column germ)
open Axis.Probe (Letter Traces)
open Equator.Loop.Time
open Light.Plane (nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j j_heat j_vacuum)
open Planar.Recovery.Plane.Cone.Physical (translation)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π Y (Element.sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {M : MomentFamily 2} {hm : RepresentsMoments g.Q M}

local notation "v₀" => nested_le U hW
local notation "Ω" => origin hν v₀ g.tends
local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large v₀ g.speed g.scale
local notation "G₀" => Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)
local notation "κ" => (fun a : ℝ => Light.Plane.time hν v₀ g.tends ((a:ℂ)*Complex.I))

open Light.Plane (rectangle compact_rectangle mem_rectangle)
open UniqueCFT.Geometry.Pulse (position develop bounded_develop continuous_position continuous_time)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open Axis.Transfer (planeComplex)

theorem planeComplex_continuous : Continuous planeComplex := by
  change Continuous fun y : Critical.Rotation.Plane => Complex.equivRealProdCLM.symm (y 0,y 1)
  fun_prop

theorem radius (b : Letter) : ∃ R > (0:ℝ), ∀ y ∈ tsupport b.plane, ‖planeComplex y‖ < R := by
  obtain ⟨R,hR⟩ := (b.plane_compact.isCompact.image planeComplex_continuous).isBounded.subset_ball 0
  refine ⟨max 1 R,lt_of_lt_of_le one_pos (le_max_left _ _),fun y hy => ?_⟩
  exact (mem_ball_zero_iff.mp (hR ⟨_,hy,rfl⟩)).trans_le (le_max_right _ _)

private theorem box_cover (b : Letter) :
    ∃ d e : ℂ, planeComplex '' tsupport b.plane ⊆ rectangle d e := by
  obtain ⟨R,_,hR⟩ := radius b
  refine ⟨⟨-R,-R⟩,⟨R,R⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans (hR y hy).le)
  obtain ⟨h₃,h₄⟩ := abs_le.mp ((Complex.abs_im_le_norm _).trans (hR y hy).le)
  exact mem_rectangle.mpr ⟨⟨h₁,h₃⟩,h₂,h₄⟩

private theorem develop_near (d e : ℂ) :
    ∃ s R : ℝ, 0 < R ∧ rectangle d e ⊆ Metric.ball 0 s ∧ develop (Metric.ball 0 s) ⊆ near R := by
  obtain ⟨s,hs⟩ := (compact_rectangle d e).isBounded.subset_ball 0
  have hk := (bounded_develop (Metric.isBounded_ball (x := (0:ℂ)) (r := s))).isCompact_closure
  obtain ⟨R,hR⟩ := (hk.image (continuous_time.abs.add continuous_position.norm)).isBounded.exists_norm_le
  refine ⟨s,|R|+1,by positivity,hs,fun p hp => ?_⟩
  have h := hR _ ⟨p,subset_closure hp,rfl⟩
  change |UniqueCFT.Geometry.Pulse.time p| + ‖position p‖ < |R| + 1
  exact lt_of_le_of_lt ((le_abs_self _).trans h) (by linarith [le_abs_self R])

theorem local_trace (T : Traces hm) (b : Letter) :
    ∃ w > 0, LocalTrace J₀ T (fun s => (G₀).net.alg (near s)) b w := by
  obtain ⟨d,e,hrect⟩ := box_cover b
  obtain ⟨s,w,hw,hs,hsub⟩ := develop_near d e
  refine ⟨w,hw,fun c hc => ?_⟩
  obtain ⟨B,hB,hsa,hact⟩ := Axis.Probe.clipped_slab_color r hν g.raw g.vanishing g.limit
    hn g.large v₀ g.speed g.scale g.probe g.cluster hm b.color b.plane_smooth b.plane_compact
    (T.limit b.color b.level b.point.2) (T.measurable b.color b.level b.point.2)
    (T.real b.color b.level b.point.2) hc hrect
  refine ⟨B,?_,hsa,hact⟩
  have hball := Light.Plane.localNet_mono hν v₀ g.tends hs hB
  have hplane : planeNet (G₀).net (Metric.ball 0 s) = localNet hν v₀ g.tends (Metric.ball 0 s) :=
    (Axis.Trace.actual_grid hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale).plane
      Metric.isOpen_ball
  rw [← hplane,planeNet_open _ Metric.isOpen_ball] at hball
  exact (G₀).net.mono hsub hball

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic
