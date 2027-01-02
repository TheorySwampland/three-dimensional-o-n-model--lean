module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Shift.Quote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Cover
import Mathlib.Tactic.Ring

/-! At any admissible signed depth the entire normalized outer row pays one exponentially small error when the insertion cutoff returns to its original size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Lag Lag.Panel
open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale)
open Meet.Reading (positive Hilbert)
open Recovery.Layer.Band.Tree (combine le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (radius)
open Actual.Ancestor.Coordinate.Center (Native)
open Actual.Jet (Fields Laws)
open Real (exp)
open scoped Classical RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w α : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {I : Type} [Fintype I] {p : Potential.Profile v g w Z D hκ r f S χ}
    {B : OrthonormalBasis I ℝ X}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open WordJet (testNorm Direction)
open PowerSeries (coeff C)
open Potential
open Actual.Ancestor.Insert (before after)
open Reverse (Test)


variable [FiniteDimensional ℝ X]

local notation "t₀" => fun s => move (-(j s:ℤ)) s


open Network
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
variable {ρ : Type} (F : Flow.Frame ρ) (z : ℝ)
    (a : Fin 2 → A → ℝ) (ha : ∀ i x, |a i x| ≤ 1)
    {J : ℕ → ℝ} (d : Directions p B)
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Actual.Test.Dual A))}

include ha in
set_option maxHeartbeats 2400000 in
theorem tail (hw : Horizon.Wide g l w J (cellScale j) p.R S)
    (hreal : Floors g Z (scaled z a))
    (hR : Meet.Trajectory.Growth g (fun s => layer (R s))) (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ h, j s/2 ≤ h → h ≤ 2*j s →
      ∀ u, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      let v := marks F 0 h u
      |Lag.volume F 0 h * (coeff k (localAt d (scaled z a) v R s (j s) (j s) x y) -
        coeff k (localAt d (scaled z a) v R s (j s) h x y))| ≤ C * exp (-1*(j s:ℝ)) := by
  obtain ⟨b,L,hh⟩ := Relay.Trace.Shift.quote (p := p) F z a ha (by decide : 1 ≤ 2) hw hreal k
  obtain ⟨C,hC,hp⟩ := actual_price B.toBasis hR k one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,hp.filter_mono hw.sub,nested d z ha hw k b L 2,
    (cell_top hw).eventually (live F 1)] with s hs hp₀ he hl h h₁ h₂ u x hx y hy
  intro v
  have hm := hs _ (hl h h₁ h₂) u
  have hu : Lag.mesh F (2*j s-h) (2*j s) = Lag.mesh F 0 h := by
    rw [← Axis.mesh_scale,← Axis.mesh_scale F 0 h,same_scale F h₂]
  have hv : marks F (2*j s-h) (2*j s) u = v := by
    unfold v
    rw [marks,marks,hu]
  dsimp only at hm
  rw [hv,Axis.volume_scale,same_scale F h₂,← Axis.volume_scale] at hm
  obtain ⟨hn,hs',hz⟩ := hm
  have ht : 0 < Lag.volume F 0 h := pow_pos (inv_pos.mpr (Lag.mesh F 0 h).property) _
  let T := Actual.Window.direction R (fun _ => -(j s:ℤ)) s
  let f := recorded d (scaled z a) v ((t₀) s) (j s)
  let g' := recorded d (scaled z a) v ((t₀) s) h
  refine (difference_scaled B.toBasis T (f := f) (g := g') (n := k) ht
    (E := exp (-((2:ℕ):ℝ)*j s)) (Real.exp_pos _).le ?_ hx hy).trans ?_
  · intro r q hq x hx
    rcases le_total (j s) h with hle|hle
    · exact he v hn hs' _ _ (Nat.div_le_self ..) hle h₂ x hx r q hq _ (hz x hx)
    have h₀ := he v hn hs' _ _ h₁ hle (by omega) x hx r q hq _ (hz x hx)
    rw [abs_mul,abs_sub_comm,← abs_mul] at h₀
    exact h₀
  refine (mul_le_mul_of_nonneg_right (hp₀ (j s)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  push_cast
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
