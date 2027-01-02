module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Select the adjacent masked sensors at the exact depth of the visit, keeping both actual free-region bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch

open Critical Filter MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Invariant bits)
open Recovery.Layer.Band.Tree (combine one)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Meet.Restart
open TreeJet (late late_high)
open Meet.Weight (actual)
open UniqueCFT.Report (Law)
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t θ η : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {l : Filter ℕ} {w N : ℕ → ℝ} {ρ : Group3 →* Equiv.Perm A}

def Sensors (ν : ProbabilityMeasure (SpinConfiguration 2)) (ψ : RealTest)
    (e : Tag.Gain) (freq τ : ℝ) {K : Reference.Channel (width m) (A × Tag.Bits)}
    (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm (A × Tag.Bits))
    (a : ℕ → ℤ → Reference.Letters (A × Tag.Bits))
    (l : Filter ℕ) (T : ℕ → ℕ) (L s : ℕ) (θ η : ℝ) :=
  ∀ L₀ : ℕ, ∀ᶠ y in late l T,
    let t := depth m L s y.1 y.2
    L₀ ≤ t ∧ ∃ V : Sensor (A × Tag.Bits) 0 t,
      ∃ W : Sensor (A × Tag.Bits) 0 (combine m t),
        W = (one V m (Meet.Terminal.rule hc)).output ∧
        Exchange.Reads ν ψ e freq τ β V (a y.1 (-(y.2:ℤ))) ∧
        Exchange.Reads ν ψ e freq τ β W (a y.1 (-(y.2:ℤ)+1)) ∧
        Restore.Passive hc V y.2 θ ∧ Restore.Passive hc V y.2 η

variable (L : ℕ)
local notation "P" => Chain.accepted ν g m z t L
local notation "Q" => Lookup.masked hν hS h hψ P freq g m z D L
local notation "K" => Lookup.channel ψ f g m z D
local notation "H" => Lookup.interior ψ f g m z D
local notation "U" => Lookup.letters hν S h ψ freq g m z t D L

theorem sensors (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hρ : Adapted f R ρ) (hi : Invariant ψ) (hk : Compatible (bits ρ) K)
    (hm : 0 < m) (hw : Meet.PositiveScale l w) (hN : Depth.Common l w N)
    (hl : l ≤ atTop) (hP : ∀ᶠ n in l, P n) (s : ℕ) (hθ : ε ≤ θ) (hη : ε ≤ η) :
    Sensors ν ψ e freq τ H (bits ρ) (fun n i => U (Depth.move i (n+s))) l
      (actual w N) L s θ η := by
  intro L₀
  have ht := Contact.passage hN hw hP
  have h₁ := Target.supply L u hm hw hN hl hP hθ L₀
  have h₂ := Target.supply L u hm hw hN hl hP hη L₀
  rw [TreeJet.late,Filter.eventually_inf_principal]
  filter_upwards [tendsto_fst.eventually ht,tendsto_fst.eventually h₁,
    tendsto_fst.eventually h₂,tendsto_snd.eventually (eventually_ge_atTop s)]
    with y hn hx hy hs hj'
  obtain ⟨n,j⟩ := y
  change s ≤ j at hs
  change j ≤ actual w N n at hj'
  let i := Depth.move (-(j:ℤ)) (n+s)
  have hc := (hn j hj' s hs).2 i le_rfl (Nat.le_add_right ..)
  have he : Depth.move (-(j:ℤ)+1) (n+s) = i+1 := by
    have := (hn j hj' s hs).1
    change i+j = n+s at this
    unfold i Depth.move at this ⊢
    omega
  obtain ⟨_,hh,_,_,h₀⟩ := hx j hj' s hs
  dsimp only
  rw [he]
  refine ⟨hh,Q i,Q (i+1),?_,Exchange.reading L u hρ hi hk i,
    Exchange.reading L u hρ hi hk (i+1),h₀,(hy j hj' s hs).2.2.2.2⟩
  simp only [Lookup.masked,Chain.report,hc,↓reduceIte]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch
end
