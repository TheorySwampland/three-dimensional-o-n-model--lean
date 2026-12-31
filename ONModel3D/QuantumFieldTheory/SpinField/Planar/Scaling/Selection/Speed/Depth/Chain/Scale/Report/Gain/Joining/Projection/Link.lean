module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Actual

/-! A trial link for the corrected channel. The input vector is
predicted after summing over a whole cell. The mean subtracted
from the output is the private score's own mean. -/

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
open Recovery.Layer.Band.Tree (combine)
open Real (log)

variable {A B U : Type} {m s n N j k L L₀ : ℕ}
    [Fintype U] [Nonempty U] [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ δ c C d D M ρ E : ℝ}
    {K : Word A m → Law U} {b : U → B} {l : List (Stage (Word A m × U))}
    {hp : ∀ S x, 0 < entries p S x}

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {q : Letters B} {hq : ∀ S y, 0 < entries q S y} {H : Word A m → Law B}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)
open Tile (experiment contain format)
variable [Nonempty B] {F : ∀ k, Word A k → ℝ} {e r T : ℝ} {Y Z : Hilbert q}

theorem linked (hh : Homogeneous p) (hh' : Homogeneous q)
    (hl : Disclosure (b ∘ Prod.snd) l) (hr : Tile.Reports hp hq H)
    (hK : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g)
    (hκ : 0 < κ) (hfloor : Lower p κ) (hδ : 0 < δ) (hk : ∀ w u, δ ≤ (K w).mass u)
    (hd : 0 < d) (hc : 0 < c) (he : 0 < e) (hrate : 0 < r)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hf : Decays p 2 d D F)
    (hs : Tails (historyLaw hp K) (charge hp K l j) M c C L₀)
    (hz : Tendsto (source hp hq K b l j) atTop (𝓝 Z))
    (hy : Adjoint H (blockSum hh m (summed p F)) Y)
    (hW : Tier.Slim hq 2 e E (Y + fluctuation hq Z))
    (hg : ∀ L R : ℕ, ∀ h : 1 ≤ R, 1 ≤ L → L₀ ≤ L → L ≤ R →
      ∀ t (u : Draw.Task l.length R), u.2.val ∈ box (3*R+2*L) →
        Deep (experiment (contain m h) hp K).mass
          ((format (contain m h) l b K (Tile.phase j R l.length)).ports j t u)
          u.2.val 0 L (T*(1+(L:ℝ))^3*exp (-(r*L)))) :
    Trial.Linked (Tile.setting A U m l.length j L₀ T
      (price m l.length D C e E |log δ| (Tile.floor A U m κ δ))
      hκ hδ hrate (rate_pos hd hc he)) m p F q (canon hq (Y + fluctuation hq Z)) := by
  refine Tile.linked hr hK hl hκ hfloor hδ hk hrate (rate_pos hd hc he) hg ?_
  intro L L' R h _ hL hR ha hw _
  exact ⟨_,_,_,result (contain m h) hp K b l F j L L' hh hh' hl hr hK hL hR ha hd hf hs hz hy
    (Tile.floor_pos hκ hδ) (abs_nonneg _) hw he hW,priced ha hd he hD hC hW.nonneg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
