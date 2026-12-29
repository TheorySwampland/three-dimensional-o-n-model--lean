module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Even
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Product

/-! Compute the disconnected term on the same subsequence.
A conjugation chosen separately for each inner orientation
leaves the product of the real magnetic moments unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Charge (reading)
open Stress.Fusion.Odd (shrink StationaryTerm)
open scoped RealInnerProductSpace Topology Classical

variable {ν : Collision.State} {K : Kernel 2} {Δ : ℝ}
    {A B P N : List (Point 2)} {m n : ℕ}

open Stress.Fusion.Cartesian (group group_map group_perm group_nodup length_group)
open Stress.Fusion.Odd (coeff distinct_word Layer.eventually_unit)
open Stress.Insertion.Radial
variable (h : Sample ν K)

include h

theorem kernel (l : Fin n → Fin 2) {x : Config 2 n} (hi : Function.Injective x)
    (w : ℂ) (t : Bool) :
    (∑ b, (w * coeff l b).re * reading K 1 (group x b t) (group x b (!t))) =
      w.re * K n l x := by
  have ht := tendsto_finsetSum Finset.univ fun b _ =>
    (h.limit ((group_perm x b t).nodup_iff.mp (List.nodup_ofFn.mpr hi))).const_mul
      (w * coeff l b).re
  refine tendsto_nhds_unique ht (((h.spin l hi).const_mul w.re).congr fun j => ?_)
  simp only [Sample.entry]
  simpa only [group_map] using!
    (Fusion.Odd.Product.scaled h.free l (h.site j ∘ x) w t (fun _ => h.unit j) 0).symm

theorem swap (ha : (A ++ B).Nodup) :
    reading K 1 A B = reading K 1 B A := by
  refine tendsto_nhds_unique (h.limit ha) ((h.limit (List.nodup_append_comm.mp ha)).congr
    fun k => ?_)
  exact Cloud.site_comm _ _ _ _ _

theorem independent {x : Config 2 n} (hi : Function.Injective x)
    (b : Fin n → Bool) (t : Bool) :
    reading K 1 (group x b t) (group x b (!t)) =
      reading K 1 (group x b true) (group x b false) := by
  cases t
  · exact swap h ((group_perm x b false).nodup_iff.mp (List.nodup_ofFn.mpr hi))
  rfl

theorem factor (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    {x : Config 2 n} {y : Config 2 m} (hi : Function.Injective x)
    (hj : Function.Injective y) (t : (Fin n → Bool) → Bool) :
    (∑ b, ∑ d, (coeff l b * coeff k d).re *
      (reading K 1 (group x b (t b)) (group x b (!(t b))) *
       reading K 1 (group y d (t b)) (group y d (!(t b))))) =
      K n l x * K m k y := by
  have he := kernel h l hi 1 true
  simp only [one_mul,Complex.one_re,Bool.not_true] at he
  conv_rhs => rw [← he,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [independent h hi b (t b),mul_comm (coeff l b).re,mul_assoc,
    ← kernel h k hj (coeff l b) (t b),Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum
end
