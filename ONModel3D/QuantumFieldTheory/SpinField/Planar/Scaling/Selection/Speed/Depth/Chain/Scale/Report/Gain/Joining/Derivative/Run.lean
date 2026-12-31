module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Process

/-! Run the actual finite trials before taking a limit. Each output may have a different exponential envelope. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open Joining.Projection (Certified Bounds)
open Passage (Process recycle)
open Carrier.Tier (Slim average Symmetric)
open Real (exp)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m : ℕ} {a : Bounds} {K : Channel (width m) A}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))}
    {t : Carrier.Balance.Track A r J b G} {β : Group3 →* Equiv.Perm A}
    {x : Process β a t s} {v : Hilbert (x.law 0)}
    {κ c C d D e E : ℝ}

theorem run_trial (h₀ : HasTrial (x.law 0) (canon (x.strict 0) v))
    (hv : ∀ i, ∃ d > (0:ℝ), ∃ D, Slim (x.strict i) 2 d D (x.run v i)) (i : ℕ) :
    HasTrial (x.law i) (canon (x.strict i) (x.run v i)) := by
  induction i with
  | zero => exact h₀
  | succ i ih =>
    obtain ⟨d,hd,D,hD⟩ := hv i
    obtain ⟨e,he,E,hE⟩ := hv (i+1)
    have hf := hD.decays (by decide) hd
    have hg := (x.symmetric i).average_decays (x.strict i) (by decide) hf
    have hl := (x.fit i).successor (x.push i) (x.run_succ v i) (half_pos hd) he
      hf.nonneg hg hE
    obtain ⟨_,_,_,_,_,hK,_,_,hc,ht⟩ := ih.average (x.symmetric i)
    exact propagate hl (x.fit i).fine (x.fit (i+1)).fine (x.strict (i+1)) hK hc ht

theorem run_gradient (h₀ : HasTrial (x.law 0) (canon (x.strict 0) v))
    (hv : ∀ i, ∃ d > (0:ℝ), ∃ D, Slim (x.strict i) 2 d D (x.run v i))
    (hκ : 0 < κ) (hl : ∀ i, Lower (x.law i) κ)
    (hc : 0 < c) (ha : ∀ i, Passage.Annular (x.law i) c C)
    (i : ℕ) {Y : Hilbert (x.law i)}
    (he : 0 < e) (hy : Slim (x.strict i) 2 e E Y)
    (heq : recycle β (x.strict i) (x.run v i) = Y) :
    Identifies (x.law i) (Carrier.gradient (x.fit i).fine (canon (x.strict i) Y) 0) := by
  obtain ⟨d,hd,D,hD⟩ := hv i
  have hf := (x.symmetric i).average_decays (x.strict i) (by decide) (hD.decays (by decide) hd)
  exact ((run_trial h₀ hv i).average (x.symmetric i)).identifies (x.fit i).fine hκ
    (hl i) (ha i) hc (half_pos hd) hf he hy heq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
