module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.MarkedRead
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Polynomial

/-! Edge and field factors plus one marked pair, indexed by the extra
point of an option type. The marked pair has two site occurrences and
no external factor of positive degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

namespace Term

variable {V κ : Type}

def Neutral : Term V → Prop
  | .edge .. | .field .. => True
  | _ => False

theorem Neutral.origin {t : Term V} (ht : t.Neutral) : t.originValue = 0 := by
  cases t <;> simp_all [Neutral,originValue]

def extend (G : κ → Term V) (i j : V) : Option κ → Term V
  | none => .edge i j 0 0
  | some k => G k

def openDegree (G : κ → Term V) : Option κ → ℕ
  | none => 0
  | some k => (G k).degree

variable [DecidableEq κ] (G : κ → Term V) (i j : V)

def openFactor (s : ℝ) : Option κ → Poly (Port (Option κ))
  | none => monomial ∅ 1
  | some k => external s (some k) (G k)

theorem openFactor_supported (s : ℝ) (k : Option κ) :
    Supported (ports k) (openFactor G s k) := by
  cases k with
  | none => exact monomial_supported (Finset.empty_subset _) 1
  | some k => exact external_supported _ _ _

variable [Fintype κ]

theorem openFactor_regular (hg : ∀ k, (G k).Admissible) {s : ℝ} (hs : 0 ≤ s)
    (hp : ∀ k, s * (G k).cap ≤ 1) (k : Option κ) :
    Regular (openDegree G k) (openFactor G s k) := by
  cases k with
  | none =>
    exact regular_low (monomial_nonneg zero_le_one ∅)
      (monomial_degree Finset.card_empty _) (show (0:ℕ) ≤ 1 by decide)
  | some k => exact external_regular hs (some k) (hg k) (hp k)

theorem open_mask :
    (diagram (extend G i j)).wires ∩ (layout (extend G i j)).mask none =
      {x none,y none,X none,Y none} := by
  change (diagram (extend G i j)).wires ∩ ports none = _
  have hd : (extend G i j none).double = true := rfl
  rw [ports,Finset.inter_insert_of_mem (x_wire _ _),Finset.inter_insert_of_mem (y_wire _ _),
    Finset.inter_insert_of_mem (X_wire _ hd), Finset.inter_insert_of_mem (Y_wire _ hd),
    Finset.inter_singleton_of_notMem (h_not_wire _ _)]
  rfl

theorem open_slots (hn : ∀ k, (G k).Neutral) :
    (diagram (extend G i j)).occurrence.card = 2 + ∑ k, openDegree G k := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _),Fintype.sum_option,Fintype.sum_option]
  rw [slots_at,openDegree,zero_add]
  simp only [extend,double,ite_true,Finset.card_pair (show
    (none (α := κ),false) ≠ (none,true) by simp)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [slots_at,extend,openDegree]
  have h := hn k
  cases he : G k <;> simp [he,Neutral,degree,double] at h ⊢

theorem open_count (hn : ∀ k, (G k).Neutral) :
    (diagram (extend G i j)).occurrence.card + ∑ k, openDegree G k =
      ((diagram (extend G i j)).wires \ (layout (extend G i j)).mask none).card + 2 := by
  have h := Finset.card_sdiff_add_card_inter (diagram (extend G i j)).wires
    ((layout (extend G i j)).mask none)
  rw [open_mask,Incidence.card_wires] at h
  have hc : ({x none,y none,X none,Y none} : Finset (Port (Option κ))).card = 4 := by
    simp [x,y,X,Y,pin]
  rw [hc] at h
  have := open_slots G i j hn
  omega

variable [Fintype V] [DecidableEq V]

def twoSite (w : V → Profile) (s : ℝ) :=
  (layout (extend G i j)).markedPoly none w (openFactor G s)

theorem twoSite_hess (w : V → Profile) (hg : ∀ k, (G k).Admissible)
    (hn : ∀ k, (G k).Neutral) {s : ℝ} (hs : 0 ≤ s) (hp : ∀ k, s * (G k).cap ≤ 1) :
    OnePositive (hess (twoSite G i j w s)) ∧ 0 ≤ twoSite G i j w s :=
  (layout (extend G i j)).marked_hess none w (openFactor_regular G hg hs hp)
    (openFactor_supported G s) (open_count G i j hn)

end Term

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
