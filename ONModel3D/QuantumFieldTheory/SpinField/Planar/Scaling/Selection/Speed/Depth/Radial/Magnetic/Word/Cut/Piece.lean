module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Count
import Mathlib.Algebra.BigOperators.Fin

/-! Index the last open word and every internal factor separately.
The resulting scalar assembly works in the full finite function space,
without a measurability assumption on a family of predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Finset Meet PowerSeries
open scoped Classical

namespace Program

variable {α β : Type} (P : Program α β) (u : Slot α β → Graph.Slot)

def factors (i : P.I) := (Sum.inl (P.free i)) ::ₘ P.done i

def item (i : P.I) (j : Fin (P.factors i).toList.length) : Slot α β :=
  (P.factors i).toList[j.val]

theorem item_mem (i : P.I) (j : Fin (P.factors i).toList.length) :
    P.item i j ∈ P.factors i := Multiset.mem_toList.mp (List.getElem_mem j.isLt)

theorem product {K : Type*} [CommMonoid K] (i : P.I) (g : Slot α β → K) :
    ∏ j, g (P.item i j) = ((P.factors i).map g).prod := by
  rw [show (∏ j, g (P.item i j)) = ((P.factors i).toList.map g).prod from
    Fin.prod_univ_fun_getElem _ _]
  exact congrArg (fun z : Multiset (Slot α β) => (z.map g).prod) (Multiset.coe_toList _)

theorem size_eq (i : P.I) : (∑ j, length (P.item i j)) = P.size i + 1 := by
  have hs : (∑ j, length (P.item i j)) = ((P.factors i).map length).sum := by
    rw [show (∑ j, length (P.item i j)) = ((P.factors i).toList.map length).sum from
      Fin.sum_univ_fun_getElem _ _]
    exact congrArg (fun z : Multiset (Slot α β) => (z.map length).sum) (Multiset.coe_toList _)
  rw [hs,factors,Multiset.map_cons,Multiset.sum_cons,length,size]
  omega

def piece (i : P.I) : Graph.Piece where
  I := Fin (P.factors i).toList.length
  slots := univ
  factor j := u (P.item i j)

theorem piece_series (i : P.I) :
    (P.piece u i).series = ((P.factors i).map fun t => (u t).series).prod :=
  P.product i (fun t => (u t).series)

theorem piece_actual (i : P.I) :
    (P.piece u i).actual = ((P.factors i).map fun t => (u t).actual).prod :=
  P.product i (fun t => (u t).actual)

def collect (w : ℝ) : (⊤ : Submodule ℝ (P.I → ℝ)) →ₗ[ℝ] ℝ where
  toFun h := w * ∑ i, P.weight i * h.val i
  map_add' h g := by
    simp only [Submodule.coe_add,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c h := by
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ac_rfl

def assembly (w : ℝ) : Graph.Assembly ℝ where
  Ω := P.I
  piece := P.piece u
  domain := ⊤
  collect := P.collect w
  coefficient k := ⟨fun i => coeff k (P.piece u i).series,Submodule.mem_top⟩
  actual := ⟨fun i => (P.piece u i).actual,Submodule.mem_top⟩
  predicted := ⟨fun i => (P.piece u i).prediction,Submodule.mem_top⟩
  graded _ _ := rfl
  ring _ := rfl
  field _ := rfl

theorem target (w : ℝ) :
    (P.assembly u w).target = w * P.finish (RingHom.id ℝ) (fun t => (u t).actual) := by
  change w * (∑ i, P.weight i * (P.piece u i).actual) = _
  simp only [piece_actual,factors,Multiset.map_cons,Multiset.prod_cons,finish,
    RingHom.id_apply,mul_assoc]

theorem homogeneous (w : ℝ) (k : ℕ) :
    (P.assembly u w).collect ((P.assembly u w).coefficient k) =
      w * coeff k (P.finish PowerSeries.C (fun t => (u t).series)) := by
  change w * (∑ i, P.weight i * coeff k (P.piece u i).series) = _
  simp only [piece_series,factors,Multiset.map_cons,Multiset.prod_cons,finish,mul_assoc,
    map_sum,coeff_C_mul]

theorem count {n : ℕ} {V K w L : ℝ} (hp : P.Budget n V)
    (hcharge : ∀ i, ∀ t ∈ P.factors i, Graph.Charge (u t) K (length t))
    (hn : (n:ℝ) + 1 ≤ L) (hw : |w| * V ≤ Real.exp L) :
    Graph.Count (P.assembly u w) K L := by
  constructor
  · intro i
    change P.I at i
    refine ⟨fun j => length (P.item i j),fun j _ => hcharge i _ (P.item_mem i j),?_⟩
    change ((∑ j, length (P.item i j)) : ℕ) ≤ L
    rw [P.size_eq i,Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left (Nat.cast_le.mpr (hp.count i)) _).trans hn
  intro h d hd hh
  change |w * (∑ i, P.weight i * h.val i)| ≤ _
  rw [abs_mul]
  have he : |∑ i, P.weight i * h.val i| ≤ V * d := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hp.signed hd))
    rw [variation,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hh i) (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg w)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hw hd)

end Program

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
