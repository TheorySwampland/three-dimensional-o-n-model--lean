module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Flow
import Mathlib.Tactic

/-! The two integrations by parts of Large.Sign.Square with the first
and second ghost flows. In particular the weight of the height term is the full mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open FixedCenter.Large.Sign (part reading height gain grad bend grad_visible gain_visible
  height_visible pderiv_height pderiv_gain reading_add reading_const_mul reading_congr)
open QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign (mass first entry first_flow entry_flow
  entry_comm continuous_first continuous_mass continuous_entry)
open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside ev_add ev_sub ev_mul ev_sum ev_C ev_X visible_X
  visible_pderiv)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {V ψ : Poly I N}
  {A : I → I → ℝ} {c : I → ℝ}

theorem square_identity (hs : ∀ i j, A i j = A j i) (hV : V ∈ visible I a a)
    (hψ : ψ ∈ visible I a a) :
    reading a V (mass A c) (height a c (grad ψ) * height a c (grad ψ)) -
      ∑ j, reading a V (first A c j) (height a c (grad ψ) * gain a A V (grad ψ) j) -
      ∑ j, (reading a V (first A c j) (gain a A V (grad ψ) j * height a c (grad ψ)) -
        ∑ i, reading a V (entry A c i j) (gain a A V (grad ψ) j * gain a A V (grad ψ) i)) =
    ∑ i, ∑ k ∈ outside a a, (c i * reading a V (first A c i) (grad ψ i k * grad ψ i k) +
      ∑ j, (A j i * reading a V (entry A c i j) (grad ψ i k * grad ψ i k) -
        reading a V (entry A c i j) (bend a V (grad ψ) i j k)) +
      ∑ j, ∑ l ∈ outside a a, reading a V (entry A c j i)
        (pderiv (i, k) (grad ψ j l) * pderiv (i, k) (grad ψ j l))) := by
  let w := grad ψ
  have hw : ∀ i k, w i k ∈ visible I a a := grad_visible hψ
  have hn := fun i => continuous_first (A := A) (c := c) i
  have t1 := part hs hn continuous_mass (first_flow hs hV) hw (height_visible (c := c) hw)
  have t2 (j : I) := part hs (fun i => continuous_entry (A := A) (c := c) i j) (hn j) (fun i => entry_flow hs hV i j) hw
    (gain_visible (A := A) hV hw j)
  have t3 (i : I) (k : Fin N) := part hs (fun m => continuous_entry (A := A) (c := c) m i) (hn i)
    (fun m => entry_flow hs hV m i) (w := fun j l => pderiv (i, k) (w j l))
      (fun j l => visible_pderiv (hw j l) _) (hw i k)
  have t4 : ∑ j, ∑ i, ∑ k ∈ outside a a,
      reading a V (entry A c i j) (w i k * pderiv (i, k) (gain a A V w j)) =
        ∑ i, ∑ k ∈ outside a a, ∑ j,
          reading a V (entry A c i j) (w i k * pderiv (i, k) (gain a A V w j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [← t1, Finset.sum_congr rfl fun j _ => (t2 j).symm, t4, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have e1 : reading a V (first A c i) (w i k * pderiv (i, k) (height a c w)) =
      c i * reading a V (first A c i) (w i k * w i k) +
        reading a V (first A c i) (w i k * height a c fun j l => pderiv (i, k) (w j l)) := by
    rw [pderiv_height i hk, mul_add, reading_add (hn i), mul_left_comm, reading_const_mul]
  have e2 (j : I) : reading a V (entry A c i j) (w i k * pderiv (i, k) (gain a A V w j)) =
      reading a V (entry A c j i) (w i k * gain a A V (fun j l => pderiv (i, k) (w j l)) j) -
        (A j i * reading a V (entry A c i j) (w i k * w i k) -
          reading a V (entry A c i j) (bend a V w i j k)) := by
    have h1 : w i k * pderiv (i, k) (gain a A V w j) =
        w i k * gain a A V (fun j l => pderiv (i, k) (w j l)) j + bend a V w i j k +
          C (-A j i) * (w i k * w i k) := by
      rw [pderiv_gain i j hk, bend, C_neg]
      ring
    have h2 : reading a V (entry A c j i) (w i k * gain a A V (fun j l => pderiv (i, k) (w j l)) j) =
        reading a V (entry A c i j) (w i k * gain a A V (fun j l => pderiv (i, k) (w j l)) j) :=
      reading_congr fun σ => by rw [entry_comm hs j i]
    rw [h1, reading_add (continuous_entry (A := A) (c := c) i j), reading_add (continuous_entry (A := A) (c := c) i j),
      reading_const_mul, h2]
    ring
  have e3 : ∑ j, ∑ l ∈ outside a a, reading a V (entry A c j i)
      (pderiv (i, k) (w j l) * pderiv (i, k) (w j l)) =
        ∑ j, ∑ l ∈ outside a a, reading a V (entry A c j i)
          (pderiv (i, k) (w j l) * pderiv (j, l) (w i k)) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
      rw [show pderiv (j, l) (w i k) = pderiv (i, k) (w j l) from pderiv_comm (j, l) (i, k) ψ]
  change reading a V (first A c i) (w i k * pderiv (i, k) (height a c w)) -
      ∑ j, reading a V (entry A c i j) (w i k * pderiv (i, k) (gain a A V w j)) =
    c i * reading a V (first A c i) (w i k * w i k) +
      ∑ j, (A j i * reading a V (entry A c i j) (w i k * w i k) -
        reading a V (entry A c i j) (bend a V w i j k)) +
      ∑ j, ∑ l ∈ outside a a, reading a V (entry A c j i)
        (pderiv (i, k) (w j l) * pderiv (i, k) (w j l))
  rw [e1, Finset.sum_congr rfl fun j _ => e2 j, e3, t3 i k, Finset.sum_sub_distrib]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
