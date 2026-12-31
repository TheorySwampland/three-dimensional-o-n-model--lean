module

public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Signal
import Mathlib.Tactic

/-! Identification of the real test with the two physical layers.
All factors of the transverse area and the temporal period are exact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Filter MeasureTheory
open Shape (Box Frequency fundamental residue phase reading widths)
open Mehler (Label)
open Reading (Pair Full)
open scoped ComplexConjugate Topology InnerProductSpace
variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} [NeZero M] {β ρ m A δ t : ℝ}

private theorem apply_sum {α : Type} (s : Finset α) (f : α → SpinSpace N) (i : Fin N) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i :=
  map_sum (EuclideanSpace.proj i : SpinSpace N →L[ℝ] ℝ) f s

theorem surface_zero (i : Fin N) (v : Layer N L) :
    surface 0 i v = ((Real.sqrt L.val * Direction.layerMean v i : ℝ) : ℂ) := by
  simp only [surface,Fock.translation_zero,map_one,mul_one,Direction.layerMean,
    PiLp.smul_apply,smul_eq_mul,apply_sum,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_div,Complex.ofReal_sum]
  ring

private def axisPair (a x : Pair N) (i : Fin N) := a.1 i * x.1 i + a.2 i * x.2 i

private theorem surface_coordinate (A : ℝ) (k : Label) (a : Pair N)
    (v : Layer N L) (i : Fin N) :
    2 * (multiplier A k * coordinate a i * surface k.val.val i v).re =
      axisPair a (Reading.mode A k v) i := by
  simp only [surface,coordinate,multiplier,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,Complex.re_sum,
    Complex.im_sum,Complex.conj_re,Complex.conj_im,zero_mul,mul_one,sub_zero,add_zero,zero_add,
    mul_zero,axisPair,Reading.mode,Reading.scale,PiLp.smul_apply,smul_eq_mul,apply_sum]
  simp_rw [mul_neg,Finset.sum_neg_distrib]
  have he (g : Square L → ℝ) :
      (∑ x, (v x).val i * g x) = ∑ x, g x * (v x).val i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he (fun x => (Fock.translation x k.val.val).re),
    he (fun x => (Fock.translation x k.val.val).im)]
  ring

private theorem mean_term (hL : Even L.val) (m A : ℝ) (r : ℕ) (c : Full N S)
    (i : Fin N) (σ : Box L M → Spin N) :
    (∑ j ∈ times L M, term m A r c i none j σ).re = c.1 i * (record S m A r σ).1 i := by
  simp only [term,orient,forward,Bool.false_eq_true,ite_false,symbol,spatial,mul_assoc,
    ← Finset.mul_sum,sub_mul,one_mul,Finset.sum_sub_distrib]
  rw [inverse_half hL,inverse_zero,surface_zero,surface_zero]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,zero_mul,
    sub_zero,record,raw,Periodic.read,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply]
  ring

private theorem selected (hL : Even L.val) (A : ℝ) (r : ℕ) (k : Label)
    (a b : Pair N) (i : Fin N) (σ : Box L M → Spin N) :
    (∑ j ∈ times L M, (multiplier A k : ℂ) *
      (coordinate a i + Sum.phase r M j * coordinate b i) * level k.val.val i j σ) =
      multiplier A k * coordinate a i * surface k.val.val i (Periodic.slice 0 σ) +
      multiplier A k * coordinate b i * surface k.val.val i (Periodic.slice (Affinity.half L r) σ) := by
  rw [← inverse_zero,← inverse_half hL,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem mode_term (hL : Even L.val) (m A : ℝ) (r : ℕ) (c : Full N S)
    (k : ↥S) (i : Fin N) (σ : Box L M → Spin N) :
    (∑ b : Bool, ∑ j ∈ times L M, term m A r c i (some (k,b)) j σ).re =
      axisPair (c.2 k).1 ((record S m A r σ).2 k).1 i +
      axisPair (c.2 k).2 ((record S m A r σ).2 k).2 i := by
  simp only [Fintype.sum_bool,term,orient,forward,Bool.false_eq_true,ite_false,ite_true,
    symbol,spatial,← map_sum]
  rw [selected hL,Complex.add_re,Complex.conj_re,← two_mul,Complex.add_re,mul_add,
    surface_coordinate,surface_coordinate]
  rfl

private theorem inner (v w : SpinSpace N) : ⟪v,w⟫_ℝ = ∑ i, v i * w i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm,dotProduct]

private theorem pair_sum (a b : Pair N) :
    (∑ i, axisPair a b i) = Characteristic.pair a b := by
  simp only [Characteristic.pair,axisPair,Finset.sum_add_distrib,inner]

theorem packet_eq (hL : Even L.val) (m A : ℝ) (r : ℕ) (c : Full N S) (σ : Box L M → Spin N) :
    (packet m A r c (times L M) σ).re = Characteristic.pairing c (record S m A r σ) := by
  rw [packet,Complex.re_sum]
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Complex.add_re]
  have he (i : Fin N) :
      (∑ k : ↥S, ∑ b : Bool, ∑ j ∈ times L M, term m A r c i (some (k,b)) j σ).re =
      ∑ k : ↥S, (axisPair (c.2 k).1 ((record S m A r σ).2 k).1 i +
        axisPair (c.2 k).2 ((record S m A r σ).2 k).2 i) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => mode_term hL m A r c k i σ
  simp only [mean_term hL,he,Finset.sum_add_distrib,Characteristic.pairing,inner]
  rw [Finset.sum_comm (f := fun i k => axisPair _ _ i),
    Finset.sum_comm (f := fun i k => axisPair _ _ i)]
  simp only [pair_sum]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end
