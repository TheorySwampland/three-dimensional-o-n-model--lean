module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Heights
import Mathlib.Tactic.Linarith

/-! The original physical record gives an admissible measurement scene for every compact magnetic test and its vacuum perturbations also at unit scale, with the same chart parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

open Critical Critical.Interaction Filter Set Metric MeasureTheory
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Scalar (Test generated generators)
open Fast (vector)
open Cap.Mark (trial)
open Congruence (Scene)
open Refined.Surface (State)
open Refined.Dyadic (step)
open Physical (thickness core_pos hull_pos)
open scoped Topology InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {c Δ t T b δ i o δ' i₀ o₀ : ℝ}
    {p₁ : ℝ × ℝ} {w : ℂ} {e : Scalar.Law Q c Δ}
    {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}
local notation "M₀" => Table.net G p₁
local notation "M₁" => planeNet G.net
local notation "s₀" => Level.orbit p₁
local notation "κ" => Loop.Ratio.radius p₁
variable [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (r : Echo.Sample G j e hΔ hT x p₁ t)


include r in
omit [TopologicalSpace.SeparableSpace H] in
theorem unit_state : State G G.vacuum 1 :=
  ⟨r.record.sample.state.net,r.record.sample.state.circles,one_pos,
    r.record.sample.state.vacuum,r.record.sample.state.vacuum⟩

include r in
theorem ordinary (hΩ : ‖G.vacuum‖ = 1) :
    Reading.Ordinary (placed M₁ 1) G.vacuum G.vacuum κ := by
  have h := unit_state r
  have g := Stabilizer.vacuum hΩ
  have hr := r.record.sample.slit
  have hu := ratio_mem r.record.sample.patch
  have he : 1-thickness κ < 1+thickness κ :=
    by linarith only [(Strong.thickness_bounds hu).1]
  have hc := g.outside h hr hΩ (hull_pos hu) isOpen_ball (Cell.hull_inside hu)
  have hi := g.pair h hr 0 (core_pos hu) he
  have hq := Stabilizer.quarter g h hr hΩ hu
  exact ⟨⟨hc,hc⟩,hi,hi,hq,hq⟩

include r in
theorem scene {y : H} (hΩ : ‖G.vacuum‖ = 1) (hy : Stabilizer.Prepared G y)
    (hd : Dyadic.Decay (placed M₁ 1) y G.vacuum) : Scene G y 1 κ := by
  obtain ⟨_,hw⟩ := hy 1 one_pos
  have m := r.record.sample
  exact (Stabilizer.at_disk (Stabilizer.all_disk m.state.net hy) (unit_state r)
    m.slit hw.unit hΩ (ratio_mem m.patch) (ordinary r hΩ) hd).scene

include hν hS hp hQ hn r in
theorem trial_scene (a : Test Q c) {α : ℂ} (hα : ‖α‖ ≤ 1/2) :
    Scene G (trial G.vacuum α (vector j a)) 1 κ := by
  obtain ⟨b,w,hb,he,_⟩ := Arc.route j a e one_pos
  rw [← he]
  have m := r.record.sample
  obtain ⟨U,k,g,hc,_,f⟩ := m.frame
  have hf := (f 1 one_pos).2
  have h₀ := Stabilizer.ready_arc hν hS hp hQ hn r w hb
  obtain ⟨_,hv,hd,_,_⟩ := Mark.regular (q := 2*Δ) hν hS hp hQ hn hΔ g r.record.supply
    r.lower (unit_state r) m.slit hf hc hα w hb
  exact scene r hf.vacuum (Stabilizer.perturbed hf.vacuum hα h₀)
    (Stabilizer.decay_comp (F := trial G.vacuum α) (Z := Arc.path j b e w)
      hd (mem_of_mem_nhds hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
