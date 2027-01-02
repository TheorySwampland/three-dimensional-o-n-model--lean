module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two reference forecasts have disjoint supports inside the first annulus. Their actual reporting depths fit the smaller record budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality

open Critical Filter Finset Real TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (Placed domain size)
open Survey (extentBox thickness)
open scoped Classical Topology

variable {m C N j g n₀ : ℕ}

open Density.Outward (Place)
open Survey (axis)
open WordJet
variable {A : Type} [Fintype A] {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {p : Site} {d k s : ℕ}
local notation "S₀" => domain m (C*j)
local notation "V₀" => TreeJet.Layout.inner m ((C*j)^N) (start m j) 0
local notation "D₀" => TreeJet.Layout.outer m (2*C*j) (d/16)

open Recovery.Layer.Band.Tree (width_extent)

theorem duration (a : Place m C j d p) :
    TreeJet.Layout.depth m (2*C*j) (d/16) + 1 ≤ C*j := by
  have hh : width m ≤ 32*thickness 4 (2*C*j) := by
    have hx : width m ≤ j := (Nat.le_mul_of_pos_left _ (by decide : 0 < 25)).trans a.large
    exact (hx.trans ((Nat.le_succ j).trans a.large_box)).trans
      (((le_max_right 1 _).trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _)).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
  have hd := a.wide.fits.bounds.1
  rw [TreeJet.Layout.cell,width_extent] at hd
  have hb := ((Nat.mul_le_mul_left _ hh).trans hd).trans ((Nat.div_le_self ..).trans a.upper)
  rw [Nat.mul_comm (width m) (width m^j)] at hb
  exact ((Nat.pow_le_pow_iff_right a.base).mp
    (Nat.le_of_mul_le_mul_right hb (width_pos m))).trans a.large_ratio

theorem record (a : Place m C j d p) (hc : Meet.Mixing.Interior K)
    (hN : 3 ≤ N) :
    Entry.Single K (C*j) (Entry.cost N (C*j)) S₀ ↑(D₀ p)
      (TreeJet.Layout.report m (2*C*j) (d/16) p) := by
  have hj : 2 ≤ C*j := by have := a.large_ratio; have := a.base; have := a.large; omega
  have hs : 2*C*j ≤ (C*j)^2 := by
    rw [mul_assoc,sq]
    exact Nat.mul_le_mul_right _ hj
  have h := a.single hc
  refine ⟨duration a,h.card.trans ?_,h.within,h.localize⟩
  unfold Entry.cost
  refine (Nat.pow_le_pow_left hs _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem inside (u : Placed m N (C*j) (start m j) 0)
    (a : Place m C j d p) (hp : ‖p‖ ≤ (d:ℝ)) : D₀ p ⊆ V₀ := by
  intro x hx
  have hl : d ≤ extentBox m j :=
    a.upper.trans (Nat.mul_le_mul_right _ (by omega))
  have hv := (norm_le_norm_sub_add x p).trans
    (add_le_add (a.wide.fits.limit hx) hp)
  apply u.room.within
  rw [sub_zero,start,Nat.cast_mul,Nat.cast_ofNat]
  have hi : ((d/16:ℕ):ℝ) ≤ d := Nat.cast_le.mpr (Nat.div_le_self ..)
  linarith only [hv,Nat.cast_le (α := ℝ) |>.mpr hl,hi,Nat.cast_nonneg (α := ℝ) d]

theorem apart (a : Place m C j d 0) :
    Disjoint (↑(D₀ 0) : Set Site) ↑(D₀ (axis d)) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hu := (norm_le_norm_sub_add (axis d) x).trans
    (add_le_add (by rw [norm_sub_rev]; exact a.wide.fits.limit hy : ‖axis d-x‖ ≤ ((d/16:ℕ):ℝ)/2)
      (by simpa only [sub_zero] using a.wide.fits.limit hx : ‖x‖ ≤ ((d/16:ℕ):ℝ)/2))
  rw [Magnet.norm_axis] at hu
  have hl : d ≤ d/16 := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hu])
  have := a.depth
  have := a.large
  have := a.base
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality
end
