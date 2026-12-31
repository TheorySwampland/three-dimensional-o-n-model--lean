module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Nested

/-! Fixed-box source estimates. The first bound holds for every
record, the second in the law of the larger box. The annulus is
only used at the center and at the smaller radius. -/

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

variable (hp : ∀ S x, 0 < entries p S x)
    {K : Word A m → Law U} {b : U → B} {l : List (Stage (Word A m × U))}

local notation "κ₀" => Tile.floor A U m κ δ

def Screen (hp : ∀ S x, 0 < entries p S x) (K : Word A m → Law U)
    (b : U → B) (l : List (Stage (Word A m × U))) (j L : ℕ) (ε : ℝ) : Prop :=
  ∀ R : ℕ, ∀ hR : 1 ≤ R, L ≤ R →
    ∀ t a, Deep (experiment (Tile.contain m hR) hp K).mass
      ((format (Tile.contain m hR) l b K (Tile.phase j R l.length)).ports j t (a,origin (8*R)))
      0 0 L ε

theorem uniform_charge (hh : Homogeneous p) (hd : Disclosure (b ∘ Prod.snd) l)
    (hκ : 0 < κ) (hl : Lower p κ) (hδ : 0 < δ) (hK : ∀ w u, δ ≤ (K w).mass u)
    (j n : ℕ) (x : Word (Word A m × U) n) :
    |charge hp K l j n x| ≤ |log δ| + l.length * |log κ₀| := by
  let R := n+1
  have hR : 1 ≤ R := Nat.succ_pos _
  have hn : n ≤ 8*R := by unfold R; omega
  let h := Tile.contain m hR
  have hv := (Tile.both h hp K).comp (forget hp K hh hn)
  obtain ⟨y,rfl⟩ := hv.surj x
  have hw : StatisticalMechanics.move 0 (box n) ⊆ box (8*R) := by
    rw [Tier.move_zero]
    exact box_subset hn
  have ht := charge_bound (i := origin (8*R)) (j := j) h hp hh hd hκ hl hδ hK hn hw y
  rw [crop_origin hn hw] at ht
  exact ht

theorem charge_error (hh : Homogeneous p) (hd : Disclosure (b ∘ Prod.snd) l)
    (hκ : 0 < κ) (hl : Lower p κ) (hδ : 0 < δ) (hK : ∀ w u, δ ≤ (K w).mass u)
    (hs : Screen hp K b l j L ε) (hL : L ≤ n) :
    (tape (blockTable p hp m n) K).mean (fun x =>
      |charge hp K l j L (project (box_subset hL) x) - charge hp K l j n x|) ≤
        l.length*(κ₀⁻¹*ε) :=
  central (Tile.contain m (Nat.succ_pos n)) hp hh hd hκ hl hδ hK (by omega)
    hL (hs (n+1) (Nat.succ_pos n) (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
