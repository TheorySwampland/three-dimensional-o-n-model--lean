module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Recover
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Size

/-! The remaining slots of an insertion, with the fixed shape base of the original test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Matrix Ladder Endpoint Report


open Schatten (norm Below)
open Ladder.Insert (Pick)
open Ladder.Walk (Entry)
open scoped Classical

variable {K J R L d u r m : ℕ} {s w A v : ℝ} {p : ℤ}

/-- Coordinates retained by a pick of the new slots. -/
def keptSlot (S : Pick d u) : Fin u ≃ ↥(S.valᶜ) :=
  Equiv.ofBijective (fun a => ⟨S.equiv (.inr a),mem_compl.mpr (S.equiv_inr_notMem a)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => by
        have he : S.equiv (.inr a) = S.equiv (.inr b) :=
          congrArg (fun i : ↥(S.valᶜ) => i.val) h
        exact Sum.inr.inj (S.equiv.injective he),by
        rw [Fintype.card_coe,card_compl,S.property,Fintype.card_fin,Fintype.card_fin]
        omega⟩)

def retain (S : Pick d u) {V : Type} (y : Fin u → V) : ↥(S.valᶜ) → V :=
  y ∘ (keptSlot S).symm

theorem retain_inj (S : Pick d u) {V : Type} : Function.Injective (retain S (V := V)) := by
  intro x y h
  funext i
  simpa [retain] using congrFun h (keptSlot S i)

theorem retain_split (S : Pick d u) {V : Type} (x : Fin (d+u) → V) (a : ↥(S.valᶜ)) :
    retain S (S.split x).2 a = x a := by
  obtain ⟨b,rfl⟩ := (keptSlot S).surjective a
  rw [retain,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

variable {V : Finset Site}

/-- No normalization is lost when the deleted slots are ignored. -/
def subweight (A : ℝ) (L R : ℕ) (v : ℝ) (p : ℤ) (e : Fin r) (D : Set ↥V)
    (B : Finset (Fin r)) (x : ↥B → ↥V) : ℝ :=
  Cap.normalize r v * (Cap.height A L R r p x * Cap.mask (Cap.slots A R p e D) B x)

theorem height_subset (B : Finset (Fin r)) {x : Fin r → ↥V} (hx : Group A R p x) :
    √(shape A L R x) ≤ Cap.height A L R r p (fun i : ↥B => x i) := by
  obtain ⟨a,ha⟩ := hx.2.2
  have hb : ((x a).val 0).toNat ≤ Cap.base A R r p := by
    rw [Int.toNat_le]
    exact_mod_cast ha.trans (Nat.le_ceil _)
  refine Real.sqrt_le_sqrt (Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_right ?_ R.cast_nonneg)))
  refine le_trans ?_ (Shape.costFrom_le (h := fun i => ((x i).val 0).toNat) ⟨a,hb⟩)
  exact sum_le_sum fun t _ => Shape.load_mono _ _
    (Shape.above_comp (h := fun i => ((x i).val 0).toNat)
      (Function.Embedding.subtype fun i => i ∈ B) t)

theorem subweight_le (hv : 0 < v) {e : Fin r} {D : Set ↥V} (B : Finset (Fin r))
    {x : Fin r → ↥V} (hx : Group A R p x) (he : x e ∈ D) :
    groupHeight A L R v x ≤ subweight A L R v p e D B (fun i : ↥B => x i) := by
  have hm : ∀ a : ↥B, Cap.slots A R p e D a (x a) :=
    fun a => ⟨hx.1 a,fun h => hx.2.1 h a,fun ha => by rw [ha]; exact he⟩
  rw [subweight,Cap.mask,ite_eq_left hm,mul_one,groupHeight,div_eq_inv_mul,Cap.normalize]
  exact mul_le_mul_of_nonneg_left (height_subset B hx) (by positivity)

theorem subweight_sq (hv : 0 < v) {D : Set ↥V} {e : Fin (d+u)} (S : Pick d u)
    {x : Fin (d+u) → ↥V} (hx : Group A R p x) (he : x e ∈ D) :
    square A L R (fun z : ↥V => (z.val 0).toNat) v x ≤
      (subweight A L R v p e D S.valᶜ (retain S (S.split x).2))^2 := by
  rw [show retain S (S.split x).2 = fun i : ↥(S.valᶜ) => x i from funext (retain_split S x),
    ← Slice.height_sq]
  exact pow_le_pow_left₀ (by unfold groupHeight; positivity) (subweight_le hv _ hx he) _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
