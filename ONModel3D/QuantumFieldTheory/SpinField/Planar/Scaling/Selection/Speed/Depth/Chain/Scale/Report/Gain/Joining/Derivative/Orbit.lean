module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Growth

/-! Reconstruct the original output only at each fixed finite step. The incoming orbit can therefore identify its actual logarithm before uniform estimates on the run are available. -/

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
open Passage (restoreRate restoreRate_pos)

theorem orbit (hK : Respects β K) (hi : ∀ i, Respects β (x.channel i))
    (h₀ : HasTrial (x.law 0) (canon (x.strict 0) v))
    (he : 0 < e) (hv : Slim (x.strict 0) 2 e E v) (hd : 0 < d)
    {B : ℕ → ℝ} (hy : ∀ i, Slim (x.strict i) 2 d (B i) (x.orbit hK v i))
    (hκ : 0 < κ) (hl : ∀ i, Lower (x.law i) κ)
    (hc : 0 < c) (ha : ∀ i, Passage.Annular (x.law i) c C) (i : ℕ) :
    Identifies (x.law i) (Carrier.gradient (x.fit i).fine
      (canon (x.strict i) (x.orbit hK v i)) 0) := by
  have hr (j : ℕ) : ∃ d > (0:ℝ), ∃ D, Slim (x.strict j) 2 d D (x.run v j) := by
    cases j with
    | zero => exact ⟨e,he,E,hv⟩
    | succ j =>
      rw [Process.run_original hi le_rfl he hd hv hy j]
      exact ⟨_,restoreRate_pos hd (a.decay_pos (by decide : 0 < 2)),_,
        x.original_slim hK le_rfl j (hy _)⟩
  exact run_gradient h₀ hr hκ hl hc ha i hd (hy i) (Process.orbit_eq hi le_rfl he hd hv hy i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
