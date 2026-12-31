module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Inspection
import Mathlib.Tactic.NormNum

/-! Choose a single exponential budget before taking limits of laws,
changing moment orders or choosing finite test radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open History (Stage Disclosure origin)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine group)
open Tile (experiment format contain)
open Carrier.Contact (Words)

variable {A B U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] {m n N j L₀ : ℕ} {d D κ δ : ℝ}
    {p : Letters A} {hp : ∀ S y, 0 < entries p S y} {K : Word A m → Law U}
    {b : U → B} {l : List (Stage (Word A m × U))}

def common (j L₀ : ℕ) (hκ : 0 < κ) (hδ : 0 < δ) (hd : 0 < d) (hD : 0 < D) : Bounds where
  j := j
  base := L₀
  κ := κ
  δ := δ
  r := d
  T := D
  c := d/4
  C := Classical.choose (Joining.Shield.terminal_rate hd hD L₀)
  letter := hκ
  kernel := hδ
  rate_pos := hd
  region := hD.le
  terminal := div_pos hd (by norm_num)
  shield := (Classical.choose_spec (Joining.Shield.terminal_rate hd hD L₀)).1.le

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {q : Letters B} {hq : ∀ S y, 0 < entries q S y} {H : Word A m → Law B}

omit [Nonempty A] in
theorem Inspected.certified (hi : Inspected hp K b l j L₀ d D)
    (hκ : 0 < κ) (hδ : 0 < δ) (hd : 0 < d) (hD : 0 < D)
    (hh : Homogeneous p) (hh' : Homogeneous q) (hl : Lower p κ)
    (hf : ∀ w u, δ ≤ (K w).mass u) (hs : Disclosure (b ∘ Prod.snd) l)
    (hr : Tile.Reports hp hq H) (ho : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g) :
    Certified (common j L₀ hκ hδ hd hD) hp hq H K b l := by
  refine ⟨hh,hh',hl,hf,hs,hr,ho,hi.grade,?_⟩
  intro w n N hn hw
  exact (Classical.choose_spec (Joining.Shield.terminal_rate hd hD L₀)).2
    (box_subset hn) hw (hi.last hn hw)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
