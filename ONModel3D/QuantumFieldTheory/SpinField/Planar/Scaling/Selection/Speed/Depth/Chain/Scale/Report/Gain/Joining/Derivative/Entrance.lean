module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Start

/-! The entrance estimate, the orbit and the root gradient all use the same microscopic interaction. -/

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

open Tier (Respects)
open Passage (Entrance)
open Joining.Projection (firstRate_pos)

variable {a₀ : Bounds} {τ : Seed.Tariff} {y : Entrance x a₀}

theorem start (hτ : 0 ≤ τ.K) (hc₀ : 0 < τ.c) (he : 0 < e)
    (ht : Trial.Whole y.law y.potential τ.M τ.core τ.start τ.K τ.k τ.c)
    (hf : Decays y.law 4 e E y.potential) :
    HasTrial (x.law 0) (canon (x.strict 0) y.vector) := by
  have hv := y.slim he le_rfl hf
  have hl := y.fit.first_link he (firstRate_pos _ le_rfl he)
    (hf.mono (by decide : 2 ≤ 4) le_rfl le_rfl) hv
  exact propagate hl y.fit.fine (x.fit 0).fine (x.strict 0) hτ hc₀
    (Joining.Projection.zero_whole ht)

theorem actual (hK : Respects β K) (hi : ∀ i, Respects β (x.channel i))
    (hτ : 0 ≤ τ.K) (hc₀ : 0 < τ.c) (he : 0 < e)
    (ht : Trial.Whole y.law y.potential τ.M τ.core τ.start τ.K τ.k τ.c)
    (hf : Decays y.law 4 e E y.potential)
    (hd : 0 < d) {B : ℕ → ℝ} (hy : ∀ i, Slim (x.strict i) 2 d (B i) (x.orbit hK y.vector i))
    (hκ : 0 < κ) (hl : ∀ i, Lower (x.law i) κ)
    (hc : 0 < c) (ha : ∀ i, Passage.Annular (x.law i) c C) (i : ℕ) :
    Identifies (x.law i) (Carrier.gradient (x.fit i).fine
      (canon (x.strict i) (x.orbit hK y.vector i)) 0) :=
  orbit hK hi (start hτ hc₀ he ht hf) (firstRate_pos _ le_rfl he) (y.slim he le_rfl hf)
    hd hy hκ hl hc ha i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
