module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Residue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Control
import UniqueCFT.Lattice.Report.Energy

/-! Uniform costs, including the initial large-letter transition.
Every cutoff uses exactly the same one-cell comparison. -/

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

theorem mean_error {Ω Θ : Type} [Fintype Ω] [Fintype Θ]
    (q : Law Ω) (ν : Law Θ) (F G : Θ → Ω → ℝ)
    (h : ∀ t, q.mean (fun x => |F t x - G t x|) ≤ ε) :
    q.mean (fun x => |ν.mean (fun t => F t x) - ν.mean (fun t => G t x)|) ≤ ε := by
  simp_rw [← ν.mean_sub]
  refine (q.mean_mono fun x => ν.abs_mean_le _).trans ?_
  rw [q.mean_comm ν (fun x t => |F t x - G t x|)]
  exact ν.mean_le h

variable (h : combine (8*R) m ≤ 8*R') (hp : ∀ S x, 0 < entries p S x)
    {K : Word A m → Law U} {b : U → B} {l : List (Stage (Word A m × U))}

local notation "J₀" => joint h hp K b (θ j R) l (Tile.phase j R l.length)
  (fun _ _ => 0) j 0 0
local notation "T₀" => format h l b K (Tile.phase j R l.length)
local notation "κ₀" => Tile.floor A U m κ δ

theorem floors (hd : Disclosure (b ∘ Prod.snd) l) (hκ : 0 < κ) (hl : Lower p κ)
    (hδ : 0 < δ) (hK : ∀ w u, δ ≤ (K w).mass u)
    (t : Residue j R) (e : Draw.Task l.length R) (n : ℕ)
    (x : Sample A U (8*R') (8*R)) :
    κ₀ ≤ (T₀).rate J₀ j n t e x := by
  have hc : Tile.Comparable T₀ (J₀).Q (κ^(box m).card * δ) :=
    fun _ _ _ he hk => Tile.replace_cost hp hκ hl hδ hK he hk
  exact (min_le_right _ _).trans
    (Tile.rate_lower (J := J₀) (Tile.complete h hd K (Tile.phase j R l.length)) hc j n t e x)

theorem charge_bound (hh : Homogeneous p) (hd : Disclosure (b ∘ Prod.snd) l)
    (hκ : 0 < κ) (hl : Lower p κ) (hδ : 0 < δ) (hK : ∀ w u, δ ≤ (K w).mass u)
    (hn : n ≤ 8*R) (hw : Trace.window n i.val ⊆ box (8*R))
    (x : Sample A U (8*R') (8*R)) :
    |charge hp K l j n (crop hw (record h x).1)| ≤ |log δ| + l.length * |log κ₀| := by
  rw [← local_average h hp K b l (fun _ _ => 0) j 0 0 hh hd hn hw x]
  apply Law.abs_mean_bound
  intro t
  have h₀ : 0 < κ₀ := Tile.floor_pos hκ hδ
  have h₁ : |(T₀).logK ((T₀).cell i x)| ≤ |log δ| := by
    let w := (record h x).1 i
    have hu := (K w.1).le_one w.2
    change |log ((K w.1).mass w.2)| ≤ _
    rw [abs_of_nonpos (Real.log_nonpos ((K _).positive _).le hu),
      abs_of_nonpos (Real.log_nonpos hδ.le ((hK _ _).trans hu))]
    exact neg_le_neg (Real.log_le_log hδ (hK _ _))
  exact fee_bound h₀ h₁ (fun a => floors h hp hd hκ hl hδ hK t (a,i) n x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
