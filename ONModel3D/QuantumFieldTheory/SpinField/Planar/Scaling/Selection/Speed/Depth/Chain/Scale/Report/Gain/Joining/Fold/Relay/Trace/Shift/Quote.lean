module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Shift.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Ordinal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the actual local reference at the displaced layer, with one exponential allowance for the wider terminal volumes. -/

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

variable {c : ℕ}
include ha in
set_option maxHeartbeats 2300000 in
theorem quote (hc : 1 ≤ c) (hw : Horizon.Wide g l w J y₀ p.R S)
    (hreal : Floors g Z (scaled z a)) (k : ℕ) :
    ∃ b L : ℕ, ∀ᶠ s in l, ∀ i, Band.Live F 1 (c*j s) i → ∀ u,
      let n := radius y₀ b s
      (c*j s)^2 ≤ n ∧ sites (c*j s) (marks F i (c*j s) u) ⊆ box n ∧
      ∀ x, ‖x‖ ≤ 1 →
      |Lag.volume F i (c*j s)| * testNorm k 1 (normalized p z a (marks F i (c*j s) u) ((t₀) s) x) ≤
        exp ((L:ℝ)*j s) := by
  obtain ⟨d₀,V,hV,hreal⟩ := hreal
  obtain ⟨ht,hr⟩ := cell_position hw
  have hj := cell_top hw
  obtain ⟨b,hb⟩ := cover F hc hj d₀
  obtain ⟨r₁,_,hp⟩ := Insert.paid (Insert.along_series p.series ht) hw.active hr k
  obtain ⟨M,hM,hroom⟩ := Advance.Forward.room hw.active b m 1
  obtain ⟨C,hC,hp⟩ := hp M hM
  obtain ⟨L,he⟩ := fee_volume F z hj k b hC hV
  obtain ⟨D₁,hvol⟩ := volume_bound F c hj
  refine ⟨b,D₁+L,?_⟩
  filter_upwards [hb,he,hp,hroom,p.supply ht hw.active hr b,ht.eventually hreal,
    ht.eventually p.geometry.positions,ht.eventually (shows p k),hvol]
    with s hb₀ hpay hp₀ hroom₀ hs hr₀ ht₀ hd hv i hi u
  intro n
  obtain ⟨h₁,h₃,h₄,h₅⟩ := hb₀ i hi
  refine ⟨h₁,h₅ u,fun x hx => ?_⟩
  have hc₀ := ((hroom₀ n le_rfl).2.1.trans (Nat.div_le_self _ 4)).trans (le_combine _ m)
  have hmeas : Insert.Measured hκ p.lower p.F ((t₀) s) x (p.R ((t₀) s)) hs k r₁ (factor y₀ C s) :=
    hp₀ x hx hs hc₀ (p.R ((t₀) s)) le_rfl (Nat.le_succ _)
  have hq : p.q ((t₀) s) (p.R ((t₀) s)) = Z ((t₀) s) := congrArg Z ht₀
  refine (mul_le_mul_of_nonneg_right (hv i) (apply_nonneg ..)).trans ?_
  rw [mul_assoc,Nat.cast_add,add_mul,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine le_trans (mul_le_mul_of_nonneg_left (marked_bound (p := p) z a ha
    hq hd x hs hmeas (marks F i (c*j s) u) ?_) (abs_nonneg _))
    (hpay 0 _ (length_bound F i _ u))
  intro v
  dsimp only
  rw [(support_marks F i _ u v).2]
  have hu := hr₀ _ h₃
  exact ⟨h₄,hu.1,hu.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₄) hV)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift
end
