module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Start

/-! The two endpoint estimates cost a single doubling of the required
moment order each. Choose the price before choosing any actual experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open History (Stage)
open Carrier.Balance (Book)
open Joining.Projection (Bounds)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m M L₀ : ℕ} {a a₀ : Bounds} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {r : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {d D c C e E : ℝ}

open Joining.Projection (firstRate_pos firstPrice)
open Carrier.Tier (Slim Respects)

theorem orbit (hK : Respects β K) (hm : 1 ≤ m)
    (hc : 0 < c) (hC : 0 < C) (L₀ : ℕ) (he : 0 < e) (E : ℝ) (a₀ : Bounds) :
    ∃ d > (0:ℝ), ∃ R > (0:ℝ), ∀ x : Passage.Process β a t s, Growth.Inspected x L₀ c C →
      ∀ o : Passage.Entrance x a₀, Decays o.law 256 e E o.potential →
      ∀ i, Slim (x.strict i) (2*(4*8)) d (R*((width m:ℝ)^3)^i) (x.orbit hK o.vector i) := by
  obtain ⟨d,hd,R,hR,h⟩ := Growth.orbit_slim (a := a) (t := t) (s := s)
    (D := firstPrice a₀ (Word A m) U s.length 128 e E)
    hK hm hc hC L₀ (by decide : 2 ≤ 64) (firstRate_pos a₀ (by decide : 2 ≤ 128) he)
  refine ⟨d,hd,R,hR,fun x hx o ho i => ?_⟩
  rw [← pow_mul]
  exact h x hx o.vector (o.slim he (by decide : 2 ≤ 128) ho) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
