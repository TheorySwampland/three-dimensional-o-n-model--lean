module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Spot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The last visited sphere still contains the marked cell and is at most a fixed number of cell widths across. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical Reference
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open SiteData (shadow)
open Meet.Marker (word Second)
open scoped Classical

variable {μ : FieldLaw 2} {X Y Z W : Field 2 → ℝ}
    {x y : Point 2} {r R D C δ : ℝ}

open Network.Diagram (radius_triangle radius_distance_comm)

variable {t : ℝ} {j n : ℕ}

namespace Spot

variable (p : Spot)

theorem stop (ht : 4 ≤ t) : ∃ L : ℕ, p.size t (L+1) < 64*p.r.val := by
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < t)).eventually
    (eventually_gt_atTop (p.R / (64*p.r.val)))).exists
  have ht' := (by linarith : 0 < t)
  refine ⟨n,(div_lt_iff₀ (pow_pos ht' _)).mpr ?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ (mul_pos (by norm_num) p.r.property)).mp
    (hn.trans_le (pow_le_pow_right₀ (by linarith : 1 ≤ t) (Nat.le_succ n)))

def depth (ht : 4 ≤ t) := Nat.find (p.stop ht)

theorem last (ht : 4 ≤ t) : p.size t (p.depth ht) ≤ 64*t*p.r.val := by
  rw [p.next ht]
  have he : p.size t (p.depth ht + 1) < 64*p.r.val := Nat.find_spec (p.stop ht)
  exact (mul_le_mul_of_nonneg_left he.le (by linarith : 0 ≤ t)).trans_eq (by ring)

theorem lower (ht : 4 ≤ t) (hj : j ≤ p.depth ht) : 64*p.r.val ≤ p.size t j := by
  cases j with
  | zero => rw [size_zero]; exact p.large
  | succ j => exact le_of_not_gt (Nat.find_min (p.stop ht) hj)

theorem outside_mono (ht : 4 ≤ t) (hj : j ≤ n) :
    p.outside t j ⊆ p.outside t n := by
  induction n, hj using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ n _ ih =>
    refine ih.trans ?_
    intro z hz
    change p.size t (n+1) ≤ radius (z-p.x)
    change p.size t n ≤ radius (z-p.origin n) at hz
    linarith! only [p.shorter ht n,p.close ht n,hz,radius_triangle z p.x (p.origin n),p.size_pos ht n]

theorem earlier (ht : 4 ≤ t) (hj : j < n) : p.shell t j ⊆ p.outside t n :=
  (p.apart ht j).trans (p.outside_mono ht hj)

theorem before (ht : 4 ≤ t) (n : ℕ) {z : Point 2} (hz : z ∈ p.shell t n) :
    radius (z-p.y) < p.R := by
  by_contra! h
  have hz' : z ∈ p.outside t 0 := by
    rw [outside,size_zero]
    exact h
  exact hz.2.not_ge (p.outside_mono ht (Nat.zero_le n) hz')

theorem separate {p q : Spot} (ht : 4 ≤ t) (hd : p.R+q.R ≤ radius (p.y-q.y)) (n j : ℕ) :
    q.shell t j ⊆ p.outside t n := by
  intro z hz
  refine p.outside_mono ht (Nat.zero_le n) ?_
  rw [outside,size_zero]
  change p.R ≤ radius (z-p.y)
  linarith! only [radius_distance_comm z p.y,hd,q.before ht j hz,radius_triangle p.y z q.y]

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
