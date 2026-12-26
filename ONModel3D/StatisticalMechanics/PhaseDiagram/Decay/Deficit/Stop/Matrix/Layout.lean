module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Order

/-! Laying out the endpoint copies of rows in a screened group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Matrix Ladder Endpoint Report


open Schatten (norm Below)
open Ladder.Insert (Pick)
open Ladder.Walk (Entry)
open scoped Classical

variable {K J R L d u r m : ℕ} {s w A v : ℝ} {p : ℤ}

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {P : Protocol ↥(slab s w R) K} {ι : Type} {𝒯 : Test i j ν R L J A P ι}
    {g : ℕ → Record K → SpinConfiguration N → ℝ}

namespace Setup

variable {E : Setup 𝒯 g m v}

variable {I : Mark R} {t : ℤ} {z : ℝ}

/-- The rows of the original test, including the whole band containing a mark. -/
abbrev Tables (V : Finset Site) (A : ℝ) (R : ℕ) (p : ℤ) (e : Fin r) (D : Set ↥V) :=
  {x : Fin r → ↥V // Group A R p x ∧ x e ∈ D}

def share (site : Fin K → ↥(slab s w R)) (m : ℕ) (I : Mark R) (q : ℕ)
    (x : Fin r → ↥(slab s w R)) (e : Fin (K+1)) :=
  if Marked (I.label s w) x ∧ q < e.val then √(mass site m x e) else 0

theorem share_le (q : ℕ) (x : Fin r → ↥(slab s w R)) :
    ∑ e, share P.site m I q x e ^ 2 ≤ 1 := by
  refine le_trans ?_ (sum_mass_le (site := P.site) (m := m) x)
  refine sum_le_sum fun e _ => ?_
  rw [share]
  split_ifs
  · exact (Real.sq_sqrt (mass_nonneg _ _)).le
  · rw [zero_pow two_ne_zero]
    exact mass_nonneg _ _

theorem share_coef (hv : 0 < v) (x : Fin r → ↥(slab s w R)) (e : Fin (K+1)) (hr : r ≤ J) :
    √(mass P.site m x e) * groupHeight A L R v x =
      coef P.site m A L R (fun a => (a.val 0).toNat) v
        (⟨⟨r,Nat.lt_succ_of_le hr⟩,x,e⟩ : Cell J K ↥(slab s w R)) := by
  have h₀ : 0 ≤ groupHeight A L R v x := by unfold groupHeight; positivity
  refine (pow_left_inj₀ (mul_nonneg (Real.sqrt_nonneg _) h₀)
    (Real.sqrt_nonneg _) two_ne_zero).mp ?_
  rw [mul_pow,Real.sq_sqrt (mass_nonneg _ _),Slice.height_sq,
    Real.sq_sqrt (mul_nonneg (square_nonneg hv _) (mass_nonneg _ _)),mul_comm]

theorem lay_weight (E : Setup 𝒯 g m v) (hi : Within (I.label s w) t z R)
    (p : ℤ) (hr : 0 < r) (hJ : r ≤ J) (q : ℕ) :
    E.board.restrict I (family _ A R p r) (q+1) =
      groupWeight (K := K) ⟨r,Nat.lt_succ_of_le hJ⟩
        (fun x : Tables (slab s w R) A R p ⟨0,hr⟩ (band _ t z R) => x.val)
        (fun x => groupHeight A L R v x.val) (fun x => share P.site m I q x.val) := by
  let Y := Tables (slab s w R) A R p ⟨0,hr⟩ (band _ t z R)
  let h : Y → ℝ := fun x => groupHeight A L R v x.val
  let c : Y → Fin (K+1) → ℝ := fun x => share P.site m I q x.val
  let n : Fin (J+1) := ⟨r,Nat.lt_succ_of_le hJ⟩
  let χ := groupWeight n (fun x : Y => x.val) h c
  funext a
  change E.board.restrict I _ _ a = χ a
  by_cases ha : ∃ (x : Y) (e : Fin (K+1)), a = ⟨n,x.val,e⟩
  · obtain ⟨x,e,rfl⟩ := ha
    have he := groupWeight_eq n (j := fun x : Y => x.val) Subtype.val_injective h c x e
    change _ = groupWeight n (fun x : Y => x.val) h c _
    rw [he,Board.restrict]
    have hx : (⟨r,x.val⟩ : Entry ↥(slab s w R)) ∈ family _ A R p r := ⟨rfl,x.property.1⟩
    simp only [Deficit.One.rear,Set.mem_ofPred_eq,Report.table,Report.final,n,hx,true_and,c,share,
      Board.coeff,board,Slice.slabScale,labelWeight,h]
    by_cases hm : Marked (I.label s w) x.val <;> by_cases hq : q+1 ≤ e.val <;>
      simp only [Nat.lt_iff_add_one_le,hm,hq,ite_true,ite_false,true_and,false_and,zero_mul]
    exact (share_coef E.positive x.val e hJ).symm
  · have hχ : χ a = 0 := by
      by_contra hχ
      exact ha (groupWeight_ne hχ)
    rw [hχ,Board.restrict]
    split_ifs with h₁
    · by_contra h₂
      obtain ⟨⟨he,hg⟩,_⟩ := h₁
      have he' : a.1.val = r := he
      have hm : Marked (I.label s w) a.2.1 := (ite_ne_right_iff.mp h₂).1
      rcases a with ⟨⟨r',hr'⟩,x,e⟩
      change r' = r at he'
      subst r'
      exact ha ⟨⟨x,hg,within_first E.thin hr hi hm⟩,e,rfl⟩
    · rfl

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
