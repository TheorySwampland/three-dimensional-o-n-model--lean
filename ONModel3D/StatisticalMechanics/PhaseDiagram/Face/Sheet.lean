module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Skew
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-! Two copies of the cubic torus form a diagonal periodic quotient.
The height is shifted by one side length on the second copy. Away from
the last layer in either distinguished direction the bond is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
  (SkewTorus skewProjection reduceHeight)

variable (k : ℕ) {i j : Fin 3} {ε : ℤ}

private theorem card_rest (j : Fin 3) : Fintype.card {l : Fin 3 // l ≠ j} = 2 := by
  change Fintype.card {l : Fin 3 // ¬l = j} = 2
  rw [Fintype.card_subtype_compl (fun l : Fin 3 => l = j),Fintype.card_fin,Fintype.card_subtype_eq]

theorem card_skewTorus (j : Fin 3) :
    Fintype.card (SkewTorus k j) = 2 * (2^(k+2))^3 := by
  rw [Fintype.card_prod,ZMod.card,Fintype.card_fun,ZMod.card,card_rest,
    show (2 : ℕ)^(k+3) = 2^(k+2) * 2 from pow_succ _ _]
  ring

def sheetPoint (i j : Fin 3) (ε : ℤ) (p : Fin 2 × DyadicTorus k) : SkewTorus k j :=
  ((↑(p.2 i).val + ↑ε * ↑(p.2 j).val) + ↑(p.1.val * 2^(k+2)),fun l => p.2 l.val)

theorem reduce_sheetPoint (i j : Fin 3) (ε : ℤ) (p : Fin 2 × DyadicTorus k) :
    reduceHeight k (sheetPoint k i j ε p).1 = p.2 i + ↑ε * p.2 j := by
  simp only [sheetPoint,map_add,map_mul,map_intCast,map_natCast,ZMod.natCast_zmod_val,
    Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]

theorem sheetPoint_injective (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1) :
    Function.Injective (sheetPoint k i j ε) := by
  intro p q he
  have hr (l : Fin 3) (hl : l ≠ j) : p.2 l = q.2 l :=
    congrFun (congrArg Prod.snd he) ⟨l,hl⟩
  have hx : p.2 = q.2 := by
    funext l
    by_cases hl : l = j
    · subst l
      have ht := congrArg (reduceHeight k) (congrArg Prod.fst he)
      rw [reduce_sheetPoint,reduce_sheetPoint,hr i hij,add_right_inj] at ht
      rcases hε with rfl | rfl <;> simpa using ht
    · exact hr l hl
  have hb (a : Fin 2) : a.val * 2^(k+2) < 2^(k+3) := by
    rw [show (2 : ℕ)^(k+3) = 2^(k+2) * 2 from pow_succ _ _,Nat.mul_comm _ 2]
    exact Nat.mul_lt_mul_of_pos_right a.isLt (by positivity)
  have ha := congrArg Prod.fst he
  dsimp only [sheetPoint] at ha
  rw [hx,add_right_inj] at ha
  have hv := congrArg ZMod.val ha
  rw [ZMod.val_natCast_of_lt (hb p.1),ZMod.val_natCast_of_lt (hb q.1)] at hv
  exact Prod.ext (Fin.ext (mul_right_cancel₀ (by positivity : (2 : ℕ)^(k+2) ≠ 0) hv)) hx

def sheetEquiv (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1) :
    (Fin 2 × DyadicTorus k) ≃ SkewTorus k j :=
  Equiv.ofBijective (sheetPoint k i j ε) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨sheetPoint_injective k hij hε,by
      rw [card_skewTorus,Fintype.card_prod,Fintype.card_fin,
        Fintype.card_fun,ZMod.card,Fintype.card_fin]⟩)

theorem sheetEquiv_apply (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1) (p : Fin 2 × DyadicTorus k) :
    sheetEquiv k hij hε p = sheetPoint k i j ε p := rfl

/-- Positive edges leaving the last layer in direction `l`, in either copy. -/
def sheetLayer (l : Fin 3) : Finset ((Fin 2 × DyadicTorus k) × Fin 3) :=
  Finset.univ.filter fun z => z.2 = l ∧ (z.1.2 l).val + 1 = 2^(k+2)

theorem mem_sheetLayer (p : Fin 2 × DyadicTorus k) (l d : Fin 3) :
    (p,l) ∈ sheetLayer k d ↔ l = d ∧ (p.2 d).val + 1 = 2^(k+2) := by
  simp [sheetLayer]

theorem card_sheetLayer_le (l : Fin 3) : (sheetLayer k l).card ≤ 2 * (2^(k+2))^2 := by
  let f (z : (Fin 2 × DyadicTorus k) × Fin 3) :=
    (z.1.1,fun d : {a : Fin 3 // a ≠ l} => z.1.2 d.val)
  have hi : Set.InjOn f (sheetLayer k l : Set _) := by
    rintro ⟨p,a⟩ ha ⟨q,b⟩ hb he
    obtain ⟨ha,hu⟩ := (mem_sheetLayer k p a l).mp ha
    obtain ⟨hb,hv⟩ := (mem_sheetLayer k q b l).mp hb
    have hfst := congrArg Prod.fst he
    have hsnd := congrArg Prod.snd he
    refine Prod.ext (Prod.ext hfst ?_) (ha.trans hb.symm)
    funext d
    by_cases hd : d = l
    · subst d
      exact ZMod.val_injective _ (Nat.add_right_cancel (hu.trans hv.symm))
    · exact congrFun hsnd ⟨d,hd⟩
  have hc := Finset.card_le_card_of_injOn f (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hi
  simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,ZMod.card,
    card_rest] using hc

def sheetSeam (i j : Fin 3) : Finset ((Fin 2 × DyadicTorus k) × Fin 3) :=
  sheetLayer k i ∪ sheetLayer k j

theorem card_sheetSeam_le (i j : Fin 3) :
    (sheetSeam k i j).card ≤ 4 * (2^(k+2))^2 := by
  exact (Finset.card_union_le _ _).trans
    ((add_le_add (card_sheetLayer_le k i) (card_sheetLayer_le k j)).trans_eq (by ring))

private theorem lift_step (p : Fin 2 × DyadicTorus k) (l d : Fin 3)
    (hp : (p,l) ∉ sheetLayer k d) :
    (↑((p.2 + dyadicProjection k (Pi.single l 1)) d).val : ZMod (2^(k+3))) =
      ↑(p.2 d).val + ↑((Pi.single l 1 : Site) d) := by
  rw [dyadicProjection_step,Pi.add_apply]
  by_cases hd : d = l
  · subst d
    have hl : (p.2 l).val + 1 < 2^(k+2) :=
      lt_of_le_of_ne (p.2 l).val_lt fun he => hp ((mem_sheetLayer k p l l).mpr ⟨rfl,he⟩)
    have hu : (1 : ZMod (2^(k+2))).val = 1 := by
      rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
    rw [Pi.single_eq_same,Pi.single_eq_same,
      ZMod.val_add_of_lt (by rw [hu]; exact hl),hu,Nat.cast_add,Nat.cast_one,Int.cast_one]
  · simp [hd]

theorem sheetEquiv_step (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1)
    (p : Fin 2 × DyadicTorus k) (l : Fin 3) (hp : (p,l) ∉ sheetSeam k i j) :
    sheetEquiv k hij hε (p.1,p.2 + dyadicProjection k (Pi.single l 1)) =
      sheetEquiv k hij hε p + skewProjection k i j ε (Pi.single l 1) := by
  have hi : (p,l) ∉ sheetLayer k i := fun h => hp (Finset.mem_union_left _ h)
  have hj : (p,l) ∉ sheetLayer k j := fun h => hp (Finset.mem_union_right _ h)
  rw [sheetEquiv_apply,sheetEquiv_apply]
  apply Prod.ext
  · simp only [sheetPoint,Prod.fst_add,lift_step k p l i hi,lift_step k p l j hj,
      skewProjection,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_add,Int.cast_mul]
    ring
  · rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end
