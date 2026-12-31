module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Ward.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Origin

/-! The unit pair starts the mixed Ward induction, fixing the scale on the magnetic kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Ward (pairAt)
open Letter.Packet.Field.Low (Outer Inner)
open Short.Spin (Seed label Prepared)
open Letter.Period.Magnetic.Short (Cloud region)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {α : ℝ} {V : Spectrum s 3} {f : Seed v} {t : MvPowerSeries (Fin r) ℝ}
    (hp : Prepared a V f t α) {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}

def unitPair : Cloud 2 := ![0,Pi.single 0 1]

theorem tip_ne : (Pi.single 0 1 : Fin 3 → ℝ) ≠ 0 := by
  intro he
  have h := congrFun he 0
  rw [Pi.single_eq_same,Pi.zero_apply] at h
  exact one_ne_zero h

theorem unitPair_injective : Function.Injective unitPair := by
  intro i j he
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd he tip_ne.symm
  · exact absurd he tip_ne
  · rfl

include hp

theorem unit_residue (M : ℕ) (h : Plane.Vertex.Joint Q) (hΔ : 0 ≤ Δ) :
    UniqueCFT.Rigidity.Arc.QuotientRing.residue a.drift M a.experiment.zero
      (Smooth.kernel a M (label V f ∘ fun _ : Fin 2 => 0) (region unitPair)) = 1 := by
  rw [Ordinary.origin a M hp.available h V f hp.full hΔ (hp.lower.trans hp.upper) _ _ _
    unitPair_injective]
  have he : (fun _ : Fin 2 => (0:Fin 2)) = ![0,0] := by funext i; fin_cases i <;> rfl
  rw [he]
  erw [v.system.geometry.pair 0 0 _ _ tip_ne.symm,ite_eq_left rfl,Stress.Geometry.interaction_radius,
    show QFTInfra.Foundation.radius (0-(Pi.single 0 1 : Fin 3 → ℝ)) = 1 by
      simp [QFTInfra.Foundation.radius,Pi.single_apply],Real.one_rpow]

theorem arc_laws {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) (hΔ : 0 ≤ Δ) (hd : Δ < 1)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : g ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ g) (n : ℕ) (hn : n ≤ M)
    (φ : B →ₐ[ℝ] RealJet n) : Laws p w V f t φ := by
  have h := Plane.Vertex.joint v.system hν hS hf hQ
  induction n with
  | zero =>
    intro q
    have hx := weight_action_nil φ t hp.base
    change scalarAction (Axis.weight φ t) ^ (1:ℕ) = 0 at hx
    rw [pow_one (scalarAction (Axis.weight φ t))] at hx
    rw [generator,spinRate,hx,add_zero]
    exact Ordinary.Ward.initial a M p w V f φ hp.available h hp.full hΔ hd (q+2)
  | succ n ih =>
    refine advance p w hp hd hν hS hf hQ tip_ne ?_ hn φ (ih (by omega) (lower a M φ))
    have hr : pairAt (Pi.single 0 1) = region unitPair := by
      funext i
      obtain ⟨j,l⟩ := i
      fin_cases j <;> rfl
    rw [Nonzero,hr,unit_residue hp M h hΔ]
    exact one_ne_zero

theorem scaling (M : ℕ) (w : Letter.Period.Neutral s) (he : Outer v) (hi : Inner v)
    (hΔ : 0 ≤ Δ) (hd : Δ < 1)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : g ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ g)
    (q : ℕ) (k : Fin q → Fin 2) (x : Cloud q) (hx : Function.Injective x) (d : Spacing) :
    let π := Letter.Period.Separated.project a.drift M
    π (a.eval M (Short.Power.character t b d.val))^q *
      π (Smooth.kernel a M (label V f ∘ k) (region (d.val • x))) =
      π (Smooth.kernel a M (label V f ∘ k) (region x)) := by
  obtain ⟨z,⟨p⟩⟩ := resolution s he hi 3 le_rfl
  exact separated_scale hp (arc_laws hp p w hΔ hd hν hS hf hQ) k x hx d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
