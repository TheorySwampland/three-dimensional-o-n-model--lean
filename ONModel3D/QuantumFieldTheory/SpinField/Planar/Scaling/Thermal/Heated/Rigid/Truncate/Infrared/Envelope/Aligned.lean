module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Envelope.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Envelope

/-! The aligned boundary obeys the same matching bound through the pinned ghost vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Envelope

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open QFTInfra.Foundation
open Uniqueness.Rank.Radial.Angular
open NonGaussian.Bridge.Arm
open Reheat.Reconstruction (Balanced)
open Uniqueness.Rank.Radial.Angular.Lattice (gap gap_one)
open Response (major edges)
open scoped Topology

variable {α C u : ℝ} {n r R : ℕ} {q : Fin n → Bool}

open Panel (Rep cap word Labels pair_larger)
open Dose.Ghost (graph pair_plus)
open NonGaussian.Bridge (response_one)

variable {β : ℝ}

theorem block (hq : Balanced q) (x : Fin n → Panel.Point r) :
    ∃ k, ∃ b : Labels r k, ∀ (V : Type) (f : Panel.Point r → V),
      signed q (f ∘ x) = word f b := by
  obtain ⟨k,e,he⟩ := hq.arrange
  let b : Labels r k := (fun i => x (e (i.castAdd k)),fun j => x (e (j.natAdd k)))
  refine ⟨k,b,fun V f => ?_⟩
  have h : signed (q ∘ e) (f ∘ x ∘ e) = signed q (f ∘ x) :=
    Fintype.prod_equiv e _ _ fun _ => rfl
  rw [← h,he,signed,Fin.prod_univ_add,Panel.word,Exterior.signal]
  simp only [Bool.false_eq_true,ite_true,ite_false,Fin.append_left,Fin.append_right,
    Reheat.Reconstruction.ends,div_eq_mul_inv,Finset.prod_mul_distrib,Function.comp_apply,b]

theorem cap_major (hβ : 0 ≤ β) (hu : 0 ≤ u) (hR : 2*r+1 ≤ R)
    (z : Config 2 n) (x : Fin n → Panel.Point r) (hq : Balanced q)
    (h : ∀ i j, i ≠ j → u^2 * pairCost β r (x j).val (x i).val ≤ C * gap α (z i) (z j)) :
    (∃ k, Rep r k (Heat.Sign.charge q (Subtype.val ∘ x))) ∧
      u^n * cap β R (Heat.Sign.charge q (Subtype.val ∘ x)) ≤ major α C q z := by
  obtain ⟨k,b,hb⟩ := block hq x
  have hx : Heat.Sign.charge q (Subtype.val ∘ x) = word Subtype.val b :=
    hb Site Subtype.val
  refine ⟨⟨k,b,hx.symm⟩,?_⟩
  let Λ := box (R-1)
  let f : Panel.Point r → ↥Λ := fun i => ⟨i.val,Cut.box_subset (by omega) i.property⟩
  let G := graph Λ hβ
  have he : cap β R (Heat.Sign.charge q (Subtype.val ∘ x)) =
      fourier G.charge G.coupling (signed q ((some ∘ f) ∘ x)) := by
    rw [hx,hb]
    exact (Exterior.aligned (f ∘ b.1) (f ∘ b.2) hβ).symm
  rw [he]
  refine graph_major G hu z _ hq fun i j hij => ?_
  have hp := pair_plus hβ (f (x i)) (f (x j))
  rw [response_one] at hp
  exact (mul_le_mul_of_nonneg_left (hp.le.trans (pair_larger hβ hR (x j) (x i)))
    (sq_nonneg _)).trans (h i j hij)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Envelope
