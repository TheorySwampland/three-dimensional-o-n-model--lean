module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Tape
import Mathlib.Tactic.Ring

/-! Shrink the bulk region while retaining a bounded exterior term.
Transport the decomposition to a full history of the private reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Tier (Route)
open Meet.Taylor (table logChange)
open Real (log exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {F U A : Type} [Fintype F] [Fintype U] [Fintype A] {P : Precision}
    {s n N k i j : ℕ} {p q : Law (Word F N)} {J : F → Law U}
    {L : Word F N → ℝ} {f : Word F s → ℝ}

omit [Fintype F] [Fintype U] in
theorem placed_tape (f : Word F s → ℝ) (v : Site) (x : Word (F × U) N) :
    placed (fun z => f (Prod.fst ∘ z)) N v x = placed f N v (Prod.fst ∘ x) := by
  unfold placed
  split <;> rfl

theorem Bulk.tape (h : Bulk P p k n (3*s) i j L f) (J : F → Law U) :
    Bulk P (Balance.tape p J) k n (3*s) i j (fun x => L (Prod.fst ∘ x))
      (fun z => f (Prod.fst ∘ z)) := by
  obtain ⟨H,hH,hB,hE⟩ := h.split
  refine ⟨fun x => h.whole _,fun x => h.cell _,fun x => H (Prod.fst ∘ x),
    fun x y e => hH _ _ (fun i hi => congrArg Prod.fst (e i hi)),fun x => hB _,?_⟩
  simp only [bulk,placed_tape]
  exact ((tape_first p J).moment _).mpr hE

theorem Bulk.shrink (h : Bulk P p k (16*s) (3*s) i j L f) (hw : Within P (16*s)) :
    Bulk P p k (8*s) (3*s) (i+2) j L f := by
  let S := box (16*s) \ box (8*s)
  let H₀ := fun x : Word F N => ∑ v ∈ S, placed f N v x
  have ho : Outside (3*s) H₀ := by
    intro x y he
    refine sum_congr rfl fun v hv => placed_outside f ?_ x y he
    exact fun hi => (mem_sdiff.mp hv).2 (box_subset (by omega) hi)
  have hb (x) : |H₀ x| ≤ P.H^(i+1) :=
    P.sum_bound S ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hw.volume)
      (fun v _ => placed_bound (P.pow_pos _).le h.cell N v x)
  obtain ⟨H,hH,hB,hE⟩ := h.split
  refine ⟨fun x => (h.whole x).trans (P.pow_mono (by omega)),
    fun x => (h.cell x).trans (P.pow_mono (by omega)),fun x => H₀ x + H x,
    fun x y e => congrArg₂ (· + ·) (ho x y e) (hH x y e),
    fun x => (P.abs_add (hb x) (hB x)).trans (P.pow_mono (by omega)),?_⟩
  refine hE.dom fun x => le_of_eq (congrArg abs ?_)
  have he : H₀ x = bulk (16*s) f x - bulk (8*s) f x :=
    sum_sdiff_eq_sub (box_subset (by omega : 8*s ≤ 16*s))
  simp only [he]
  ring

variable {M : Word F N → ℝ} {g : Word F s → ℝ}

theorem Bulk.add (h : Bulk P p k n (3*s) i j L f) (h' : Bulk P p k n (3*s) i j M g)
    (hk : 0 < k) : Bulk P p k n (3*s) (i+1) (j+1)
      (fun x => L x + M x) (fun z => f z + g z) := by
  obtain ⟨H,hH,hB,hE⟩ := h.split
  obtain ⟨Y,hY,hC,hD⟩ := h'.split
  refine ⟨fun x => ?_,fun x => ?_,fun x => H x + Y x,
    fun x y e => congrArg₂ (· + ·) (hH x y e) (hY x y e),fun x => ?_,?_⟩
  · simpa only [max_self] using P.abs_add (h.whole x) (h'.whole x)
  · simpa only [max_self] using P.abs_add (h.cell x) (h'.cell x)
  · simpa only [max_self] using P.abs_add (hB x) (hC x)
  refine ((hE.join hD hk).relax (by omega : max j j+1 ≤ j+1)).dom
    fun x => le_of_eq (congrArg abs ?_)
  have he : bulk n (fun y => f y + g y) x = bulk n f x + bulk n g x := by
    rw [bulk,bulk,bulk,← sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_
    unfold placed
    split <;> simp
  rw [he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
