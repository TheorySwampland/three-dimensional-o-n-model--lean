module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Supply

/-! Extend both passivity estimates to the entire available history by compensating the increase in depth with a shift of the terminal index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Domain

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
    let t := Relay.Epoch.depth m L s y.1 y.2
    L₀ ≤ t ∧ ∃ V : Sensor (A × Tag.Bits) 0 t,
      ∃ W : Sensor (A × Tag.Bits) 0 (combine m t),
        W = (one V m (Meet.Terminal.rule hc)).output ∧
        Exchange.Reads ν ψ e freq τ β V (a y.1 (-(y.2:ℤ))) ∧
        Exchange.Reads ν ψ e freq τ β W (a y.1 (-(y.2:ℤ)+1)) ∧
        Relay.Restore.Passive hc V (T y.1) θ ∧ Relay.Restore.Passive hc V (T y.1) η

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
  have h₁ := Target.supply L u hm hw hN hl hP hθ L₀
  have h₂ := Target.supply L u hm hw hN hl hP hη L₀
  have hv := Relay.Restore.supply L u hρ hi hk hm hw hN hl hP hθ L₀
  rw [TreeJet.late,Filter.eventually_inf_principal]
  filter_upwards [tendsto_fst.eventually h₁,tendsto_fst.eventually h₂,
    tendsto_fst.eventually hv,tendsto_snd.eventually (eventually_ge_atTop s)]
    with y hx hy hv' hs hj'
  obtain ⟨n,j⟩ := y
  change s ≤ j at hs
  let a := actual w N n
  change j ≤ a at hj'
  let b := a-j+s
  have hb : b ≤ a := by unfold b; omega
  have he : Depth.move (-(a:ℤ)) (n+b) = Depth.move (-(j:ℤ)) (n+s) := by
    unfold Depth.move b
    omega
  obtain ⟨_,hL,_,_,h₀⟩ := hx a le_rfl b hb
  have hp := (hy a le_rfl b hb).2.2.2.2
  rw [he] at hL h₀ hp
  let i := Depth.move (-(j:ℤ)) (n+s)
  obtain ⟨_,_,hshift,hV,hW,_⟩ := hv' j hj' s hs
  rw [← hshift] at hW
  exact ⟨hL,Q i,(one (Q i) m (Meet.Terminal.rule H)).output,rfl,hV,hW,h₀,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Domain
end
