module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Inspection

/-! Only the actual bonds from each initial complete block to its terminal
output are needed. The exponential rate is fixed before both endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent width_extent)
open History (Stage)
open Carrier.Balance (Book)
open Joining.Projection (Bounds Adjoint)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Respects)
open Real (exp)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m i j k L₀ : ℕ} {a : Bounds} {K : Channel (width m) A}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {d D c C : ℝ}
    (x : Passage.Process β a t s)

open Joining.Projection (costAt historyLaw)
open Critical.Cut (box_subset)

def Inspected (L₀ : ℕ) (d D : ℝ) : Prop :=
  ∀ i k : ℕ, ∀ {w n N : ℕ}, n ≤ N → 2*w+32 ≤ n → L₀ ≤ n-4 →
    Deep (historyLaw (x.strict i) (kernel x i k) N).mass (Joining.Shield.coarse Prod.snd)
      0 w (n-4) (costAt d D (n-4))

def Shielded (c C : ℝ) : Prop :=
  ∀ i k : ℕ, ∀ {w n N : ℕ} (hn : n ≤ N), 2*w+32 ≤ n →
    Balance.Shield (historyLaw (x.strict i) (kernel x i k) N) Prod.snd w
      (box_subset hn) (C*exp (-(c*n)))

variable {x}

theorem shielded (hd : 0 < d) (hD : 0 < D) (L₀ : ℕ) :
    ∃ C > (0 : ℝ), ∀ x : Passage.Process β a t s, Inspected x L₀ d D → Shielded x (d/4) C := by
  obtain ⟨C,hC,h⟩ := Joining.Shield.terminal_rate hd hD L₀
  exact ⟨C,hC,fun x hx i k _ _ _ hn hw => h _ hw (hx i k hn hw)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
