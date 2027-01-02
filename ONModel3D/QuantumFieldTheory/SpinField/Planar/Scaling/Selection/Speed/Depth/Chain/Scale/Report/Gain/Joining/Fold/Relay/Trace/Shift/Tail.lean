module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Shift.Quote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Cover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Remove the wider cutoff directly on the common local layer. The large radius is charged once, before the differentiated pullback. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics Lag Lag.Panel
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
set_option maxHeartbeats 2300000 in
theorem tail {c : ℕ} (hc : 1 ≤ c) (hw : Horizon.Wide g l w J y₀ p.R S)
    (hreal : Floors g Z (scaled z a))
    (hR : Meet.Trajectory.Growth g (fun s => layer (R s))) (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i, Band.Live F 1 (c*j s) i →
      ∀ u, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      let v := marks F i (c*j s) u
      |Lag.volume F i (c*j s) * (coeff k (localAt d (scaled z a) v R s (j s) (j s) x y) -
        coeff k (localAt d (scaled z a) v R s (j s) (c*j s) x y))| ≤ C * exp (-1*(j s:ℝ)) := by
  obtain ⟨b,L,hh⟩ := quote (p := p) F z a ha hc hw hreal k
  obtain ⟨C,hC,hp⟩ := actual_price B.toBasis hR k one_pos
  obtain ⟨ht,hr⟩ := cell_position hw
  have h₀ := cutoff d ht hw.active hr k b (2*(2+L))
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,hp.filter_mono hw.sub,h₀,p.supply ht hw.active hr b,
    (cell_top hw).eventually_ge_atTop 4,ht.eventually (measured_scaled d z a k)]
    with s hs hp₀ he hs' hj hv i hi u x hx y hy
  intro v
  obtain ⟨hn,hu,hz⟩ := hs i hi u
  have ht : 0 < Lag.volume F i (c*j s) := pow_pos (inv_pos.mpr (Lag.mesh F i (c*j s)).property) _
  let T := Actual.Window.direction R (fun _ => -(j s:ℤ)) s
  let f := recorded d (scaled z a) v ((t₀) s) (j s)
  let g' := recorded d (scaled z a) v ((t₀) s) (c*j s)
  have h₁ : window y₀ s ^ 2 ≤ (((j s)^2:ℕ):ℝ) := by
    have hj' : (4:ℝ) ≤ j s := by exact_mod_cast hj
    rw [cell_log,Nat.cast_pow]
    exact pow_le_pow_left₀ (by linarith only [hj']) (sub_le_self _ zero_le_one) 2
  have h₂ : j s ≤ c*j s := Nat.le_mul_of_pos_left _ hc
  have h₃ := Nat.pow_le_pow_left h₂ 2
  have hu₀ := (sites_mono (u := v) h₂).trans hu
  refine (difference_scaled B.toBasis T (f := f) (g := g') (n := k) ht
    (E := exp (-((2:ℕ):ℝ)*j s)) (Real.exp_pos _).le ?_ hx hy).trans ?_
  · intro l h h₄ x hx
    have h₅ := he _ le_rfl hs' h₃ hn h₁ x hx l
      (product _ v a ∘ Meet.Reading.project hu) (fun _ => product_bound a ha _)
    unfold f g'
    rw [hv v hs' (h₃.trans hn) hu₀ l x h h₄,hv v hs' hn hu l x h h₄,
      product_eq a hu₀ hu]
    exact (normalized_bound h₅ h₄ _ _).trans ((mul_le_mul_of_nonneg_right (hz x hx)
      (pow_nonneg (Real.exp_pos _).le _)).trans (cell_error hj L 2))
  refine (mul_le_mul_of_nonneg_right (hp₀ (j s)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  push_cast
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift
end
