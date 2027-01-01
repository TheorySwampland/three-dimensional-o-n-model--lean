module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Region

/-! Compare the shifted curtain with two concentric masks without extending the probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open scoped Classical

variable {A X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s k r n N M : ℕ} {v : Site} {d D c B δ : ℝ} {H : ℕ → Layers A}

open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop atSite Sees chart localChart table_crop add_inside neg_inside)
open Chain.Scale.Report.Gain (ReadsOn)
open StatisticalMechanics (mem_move)
open Critical.Cut (box_subset)
open Real (exp)

local notation "τ" => StatisticalMechanics.move


def band (N : ℕ) (v : Site) (y : Word A M) :=
  chart (Exterior.mask (τ v (box (N/2)))) y

theorem unit_site (hv : ‖v‖ ≤ 1) : v ∈ box 1 := by
  simpa only [Critical.mem_box_norm,Nat.cast_one] using hv

theorem band_read {y z : Word A M} (he : band N v y = band N v z)
    (i : ↥(box M)) (hi : i.val ∉ τ v (box (N/2))) : y i = z i := by
  simpa only [band,chart,Exterior.mask,ite_eq_right hi,Option.some.injEq] using congrFun he i

theorem captures (hv : ‖v‖ ≤ 1) (hn : 32 ≤ N) :
    τ v (box (N/2)) ⊆ box ((4*N-1)/4) :=
  move_inside (unit_site hv) (by omega)

theorem sees_outer (hv : ‖v‖ ≤ 1) (hn : 32 ≤ N) (hm : 32*N ≤ M)
    (y z : Word A M) (hh : band N v y = band N v z) :
    outer M y = outer M z := by
  funext i
  have hi := (mem_sdiff.mp i.property).2
  exact band_read hh ⟨i.val,(mem_sdiff.mp i.property).1⟩
    (fun h => hi (box_subset (by omega : (4*N-1)/4 ≤ M/4) (captures hv hn h)))

variable {h : τ v (box (4*N)) ⊆ box M}

theorem sees_curtain (y z : Word A M) (hh : band N v y = band N v z) :
    Lattice.curtain N (crop h y) = Lattice.curtain N (crop h z) := by
  funext i
  exact band_read hh (atSite h i.val) fun e => i.property ((mem_move _ _).mp e)

theorem sees_local (hn : 32 ≤ N) (hv : ‖v‖ ≤ 1) (h₀ : box (4*N-1) ⊆ box M) :
    Sees (Lattice.curtain N ∘ (crop h : Word A M → _))
      (localChart (Exterior.mask (τ v (box (N/2)))) h₀) := by
  intro x y he
  funext i
  let j : ↥(box M) := ⟨i.val,h₀ i.property⟩
  change Exterior.mask _ i.val (x j) = Exterior.mask _ i.val (y j)
  unfold Exterior.mask
  split
  · rfl
  rename_i hi
  have hq : -v+i.val ∈ box (4*N) :=
    add_inside (neg_inside (unit_site hv)) i.property (by omega)
  have hu : -v+i.val ∉ box (N/2) := by
    intro h'
    exact hi (by simpa using (mem_move v _).mpr h')
  have hm : atSite h ⟨-v+i.val,hq⟩ = j := Subtype.ext (by simp [atSite,j])
  have ht := congrFun he ⟨⟨-v+i.val,hq⟩,hu⟩
  change x (atSite h ⟨-v+i.val,hq⟩) = y (atSite h ⟨-v+i.val,hq⟩) at ht
  rw [hm] at ht
  rw [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
