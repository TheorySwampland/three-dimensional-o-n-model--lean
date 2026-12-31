module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Coin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Setting

/-! Compare the corrected scores on two nested words. Both are
calculated on the same larger experiment, then the exterior record is
forgotten exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Trial (Joint)
open Draw (Tape Cell)
open Real (exp log)
open scoped Classical

open History (Stage Disclosure origin)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine)
open Tile (Sample record experiment format joint θ Residue)
open Critical.Cut (box_subset)
open Meet.Reading (project)

variable {A B U : Type} {m R R' L L' j n N : ℕ} {i : Cell R}
    [Fintype U] [Nonempty U] [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ δ ε : ℝ}

variable (h : combine (8*R) m ≤ 8*R') (hp : ∀ S x, 0 < entries p S x)
    {K : Word A m → Law U} {b : U → B} {l : List (Stage (Word A m × U))}

local notation "J₀" => joint h hp K b (θ j R) l (Tile.phase j R l.length)
  (fun _ _ => 0) j 0 0
local notation "T₀" => format h l b K (Tile.phase j R l.length)
local notation "κ₀" => Tile.floor A U m κ δ

theorem nested (hh : Homogeneous p) (hd : Disclosure (b ∘ Prod.snd) l)
    (hκ : 0 < κ) (hl : Lower p κ) (hδ : 0 < δ) (hK : ∀ w u, δ ≤ (K w).mass u)
    (hn : n ≤ 8*R) (hL : L ≤ n)
    (hw : Trace.window n i.val ⊆ box (8*R)) (hw' : Trace.window L i.val ⊆ box (8*R))
    (hs : ∀ t a, Deep (experiment h hp K).mass ((T₀).ports j t (a,i)) i.val 0 L ε) :
    (tape (blockTable p hp m (8*R)) K).mean (fun x =>
      |charge hp K l j L (crop hw' x) - charge hp K l j n (crop hw x)|) ≤
        l.length*(κ₀⁻¹*ε) := by
  let g (r : ℕ) (t : Residue j R) := (T₀).fee J₀ j r t i
  have he (t : Residue j R) :
      (experiment h hp K).mean (fun x => |g L t x - g n t x|) ≤ l.length*(κ₀⁻¹*ε) :=
    prefix_error (J := J₀) (W := T₀) (j := j) (t := t) hL (Tile.floor_pos hκ hδ) i
      (fun a => floors h hp hd hκ hl hδ hK t (a,i)) (hs t)
  rw [← (Tile.both h hp K).mean]
  refine le_trans ?_ (mean_error (experiment h hp K) (θ j R) (g L) (g n) he)
  refine (experiment h hp K).mean_mono fun x => ?_
  unfold g
  rw [local_average h hp K b l (fun _ _ => 0) j 0 0 hh hd (hL.trans hn) hw' x,
    local_average h hp K b l (fun _ _ => 0) j 0 0 hh hd hn hw x]

omit [Nonempty A] [Nonempty U] in
theorem forget (hp : ∀ S x, 0 < entries p S x) (K : Word A m → Law U)
    (hh : Homogeneous p) (hn : n ≤ N) :
    Image (tape (blockTable p hp m N) K) (tape (blockTable p hp m n) K)
      (project (box_subset hn)) := by
  rw [← crop_zero (box_subset hn)]
  exact history_crop hp hh _ K

theorem crop_origin {X : Type} (hn : n ≤ 8*R)
    (hw : Trace.window n (origin (8*R)).val ⊆ box (8*R)) :
    crop (F := X) hw = project (box_subset hn) := crop_zero (box_subset hn)

theorem central (hh : Homogeneous p) (hd : Disclosure (b ∘ Prod.snd) l)
    (hκ : 0 < κ) (hl : Lower p κ) (hδ : 0 < δ) (hK : ∀ w u, δ ≤ (K w).mass u)
    (hn : n ≤ 8*R) (hL : L ≤ n)
    (hs : ∀ t a, Deep (experiment h hp K).mass
      ((T₀).ports j t (a,origin (8*R))) 0 0 L ε) :
    (tape (blockTable p hp m n) K).mean (fun x =>
      |charge hp K l j L (project (box_subset hL) x) - charge hp K l j n x|) ≤
        l.length*(κ₀⁻¹*ε) := by
  have hu (r : ℕ) (hr : r ≤ 8*R) : StatisticalMechanics.move 0 (box r) ⊆ box (8*R) := by
    rw [Tier.move_zero]
    exact box_subset hr
  have ht := nested (j := j) (i := origin (8*R)) h hp hh hd hκ hl hδ hK hn hL
    (hu n hn) (hu L (hL.trans hn)) hs
  rw [← (forget hp K hh hn).mean]
  rw [crop_origin (hL.trans hn) (hu L (hL.trans hn)),crop_origin hn (hu n hn)] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
