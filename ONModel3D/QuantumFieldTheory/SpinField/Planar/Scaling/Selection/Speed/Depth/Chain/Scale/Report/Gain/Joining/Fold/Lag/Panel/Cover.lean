module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Ordinal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Visit
import Mathlib.Tactic.Ring

/-! Uniformly over all outer templates compare the two nested local truncations after the same center and derivative have been restored. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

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


open Shift.Scale (Bounded factor)
open Network
variable [FiniteDimensional ℝ X] {ρ : Type} (F : Flow.Frame ρ)
    (z : ℝ) (a : Fin 2 → A → ℝ) (ha : ∀ i x, |a i x| ≤ 1)
    {J : ℕ → ℝ}
local notation "t₀" => fun s => move (-(j s:ℤ)) s
local notation "y₀" => cellScale j

open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
variable (d : Directions p B)
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Actual.Test.Dual A))}

include ha in
theorem cutoff_difference (hw : Horizon.Wide g l w J y₀ p.R S)
    (hreal : Floors g Z (scaled z a))
    (hR : Meet.Trajectory.Growth g (fun s => layer (R s))) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i : ℕ, 4*i ≤ j s → ∀ u, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      let w₀ := marks F i (j s) u
      |volume F i (j s) * (coeff n (localAt d (scaled z a) w₀ R s (j s) (j s) x y) -
        coeff n (localAt d (scaled z a) w₀ R s (j s) (j s+1) x y))| ≤ C * exp (-1*(j s:ℝ)) := by
  obtain ⟨b,L,hh⟩ := reference_bound (p := p) F z a ha hw hreal n
  obtain ⟨C,hC,hp⟩ := actual_price B.toBasis hR n one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,hp.filter_mono hw.sub,recorded_tail d z ha hw n b L 2]
    with s hs hp₀ ht i hi u x hx y hy
  intro w₀
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hs i hi u
  have hv : 0 < volume F i (j s) := pow_pos (inv_pos.mpr (mesh F i (j s)).property) _
  let T := Actual.Window.direction R (fun _ => -(j s:ℤ)) s
  let f := recorded d (scaled z a) w₀ ((t₀) s) (j s)
  let h := recorded d (scaled z a) w₀ ((t₀) s) (j s+1)
  have he := difference_scaled B.toBasis T (f := f) (g := h) (n := n) hv
    (E := exp (-((2:ℕ):ℝ)*j s)) (Real.exp_pos _).le
    (fun r k hk z hz => ht _ h₀ h₁ w₀ h₂ z hz r k hk _ (h₃ z hz)) hx hy
  refine he.trans ((mul_le_mul_of_nonneg_right (hp₀ (j s)) (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_assoc,← Real.exp_add]
  push_cast
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
