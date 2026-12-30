module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Entry
import Mathlib.Tactic.Linarith

/-! A single magnetic letter obeys the physical energy jump on a total set of words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump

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

variable {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {a b e q : ℝ}
    {L : Fin m → Letter} {B : Fin n → Letter} {c : Letter}

open Radial.Magnetic (actor actor_apply Reads act)
local notation "P" => fun d : ℝ => Planar.Recovery.Plane.Embedding.translation hν g.raw
  g.vanishing g.limit (Pi.single 0 d)
local notation "H" => Hilbert hν v₀ g.tends

theorem plate_covers (c : Letter) :
    ∃ r > (0:ℝ), ∀ q ≥ r, ∀ y ∈ tsupport c.plane,
      plateAt q =ᶠ[𝓝 (Axis.Transfer.planeComplex y)] fun _ => 1 := by
  obtain ⟨r,hr,h⟩ := Magnetic.radius c
  refine ⟨r,hr,fun q hq y hy => ?_⟩
  have ht : ‖Axis.Transfer.planeComplex y‖ < 4*q := by linarith [h y hy]
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds ht] with z hz
  exact plateAt_one (hr.trans_le hq) (le_of_lt hz)

theorem jump (X : Column g) (T : Traces hm) : Magnetic.Jump hW r hn X T := by
  intro c
  obtain ⟨s,hs,hcover⟩ := plate_covers c
  refine ⟨s,hs,?_⟩
  rintro q hq a ha b hb u ⟨m,L,x,hx,hi,hu⟩ v ⟨n,B,y,hy,hj,hv⟩
  have h₁ : Separated x := ⟨hx,hi⟩
  have h₂ : Separated y := ⟨hy,hj⟩
  have hc : Covered (join L B c) (center m n) q := by
    unfold Covered
    rw [join_center]
    exact hcover q hq
  have h := sheet_jump X.stress.charges (fields X) (hs.trans_le hq) hc
    (path_left h₁ h₂ ha hb) (path_right h₁ h₂ ha hb)
  have hz := energy hW r hn h₁ h₂ hu hv c ha hb X
  simp only [LinearIsometry.coe_toContinuousLinearMap]
  rw [hz]
  refine ((Complex.continuous_ofReal.tendsto _).comp h).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (plane_read hW r hn X h₁ h₂ hu hv c ha hb he q).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump
