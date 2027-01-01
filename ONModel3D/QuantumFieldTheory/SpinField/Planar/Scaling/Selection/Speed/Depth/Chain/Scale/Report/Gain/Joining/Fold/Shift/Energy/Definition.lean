module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Geometry

/-! Separate long interactions before translating the central part of the extensive potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Energy

open Finset PowerSeries WordJet
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open Chain.Scale.Report.Gain.Carrier (energy energy_word energy_support Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop atSite Sees chart localChart table_crop add_inside neg_inside)
open StatisticalMechanics (mem_move)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move
variable {A : Type} {i j k r n N M : ℕ} {u v : Site} {d D c B δ : ℝ}
    {H : ℕ → Layers A} {I : Finset ℕ} {V : Finset Site}

def radii (M : ℕ) := range (M/16+1)
def sites (M : ℕ) := box (3*M/4)

def term (G : Layers A) (r : ℕ) (u : Site) (x : Word A M) :=
  if h : τ u (box r) ⊆ box M then G r (crop h x) else 0

def sum (H : ℕ → Layers A) (I : Finset ℕ) (V : Finset Site) (x : Word A M) : Direction :=
  PowerSeries.mk fun j => match j with
    | 0 => 0
    | j+1 => ∑ r ∈ I, ∑ u ∈ V, term (H j) r u x

theorem zero (H : ℕ → Layers A) (I : Finset ℕ) (V : Finset Site) (x : Word A M) :
    constantCoeff (sum H I V x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,sum,coeff_mk]

theorem succ (H : ℕ → Layers A) (I : Finset ℕ) (V : Finset Site) (x : Word A M) (i : ℕ) :
    coeff (i+1) (sum H I V x) = ∑ r ∈ I, ∑ u ∈ V, term (H i) r u x := by
  rw [sum,coeff_mk]

theorem entire (H : ℕ → Layers A) (M : ℕ) :
    Marginal.energySeries H M = sum H (radii M) (sites M) := by
  funext x
  ext i
  cases i with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
      Marginal.energy_zero,zero]
  | succ i =>
    rw [Marginal.energy_succ,succ,energy]
    unfold radii sites
    rw [← sum_coe_sort (range (M/16+1)) (fun r => ∑ u ∈ box (3*M/4), term (H i) r u x)]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_coe_sort (box (3*M/4)) (fun u => term (H i) r.val u x)]
    refine sum_congr rfl fun u _ => ?_
    have hr := r.property
    have hu := u.property
    rw [term,dite_eq_left (energy_support (Nat.lt_succ_iff.mp (mem_range.mp hr)) hu)]
    rfl

def core (H : ℕ → Layers A) (N : ℕ) := sum (M := 4*N) H (radii (4*N)) (box N)
def short (H : ℕ → Layers A) (N M : ℕ) := sum (M := M) H (radii (4*N)) (sites M)
def tail (H : ℕ → Layers A) (N M : ℕ) :=
  sum (M := M) H (radii M \ radii (4*N)) (sites M)

theorem separate (h : 4*N ≤ M) (H : ℕ → Layers A) (x : Word A M) :
    Marginal.energySeries H M x = tail H N M x + short H N M x := by
  rw [entire]
  ext i
  cases i with
  | zero => simp only [coeff_zero_eq_constantCoeff_apply,map_add,short,tail,zero,add_zero]
  | succ i =>
    rw [map_add,short,tail,succ,succ,succ]
    exact (sum_sdiff (range_mono (by omega : 4*N/16+1 ≤ M/16+1))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Energy
end
