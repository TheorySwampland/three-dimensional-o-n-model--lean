module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Gap

/-! Use a signed sum over nonempty deletions to reconstruct a local approximation on a common smaller panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Critical.Cut (box_subset)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Meet.Reading.Orbit.Insertion (Degree)
open scoped Classical

variable {X A B : Type} {s r a m n k N l d t i j : ℕ} {z : Site}
    {f g : Word X s → ℝ} {P : Precision} {R : Finset (Fin (d+1))}

abbrev Flags (d : ℕ) := Finset (Fin (d+1))

def holes (d : ℕ) : Finset (Flags d) :=
  (univ : Finset (Fin (d+1))).powerset.erase ∅

def rebuild (F : Flags d → X → ℝ) :=
  ∑ S ∈ holes d, -(((-1:ℤ)^S.card) • F S)

theorem holes_nonempty (h : R ∈ holes d) : R.Nonempty :=
  ne_empty_iff_nonempty.mp (mem_erase.mp h).1

theorem holes_size (hu : Fibre.Budget P d) : ((holes d).card:ℝ) ≤ P.H := by
  refine le_trans ?_ hu.recovery
  exact_mod_cast (card_le_card (erase_subset (∅ : Flags d) univ.powerset)).trans_eq
    (by rw [card_powerset,card_univ,Fintype.card_fin])

theorem rebuild_apply (F : Flags d → X → ℝ) (x : X) :
    rebuild F x = ∑ S ∈ holes d, -((-1:ℝ)^S.card * F S x) := by
  simp only [rebuild,Finset.sum_apply,Pi.neg_apply,Pi.smul_apply]
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem rebuild_eq {F : Flags d → X → ℝ} (h : Degree d F) :
    F ∅ = rebuild F := by
  have he := h.alternating univ (by simp)
  rw [← add_sum_erase _ _ (show (∅ : Flags d) ∈ univ.powerset from
    mem_powerset.mpr (empty_subset _)),card_empty,pow_zero,one_smul] at he
  rw [eq_neg_of_add_eq_zero_left he,← sum_neg_distrib]
  rfl

theorem rebuild_bound {F : Flags d → X → ℝ} (hu : Fibre.Budget P d)
    (hf : ∀ S ∈ holes d, ∀ y, |F S y| ≤ P.H^i) (x : X) :
    |rebuild F x| ≤ P.H^(i+1) := by
  rw [rebuild_apply]
  refine P.sum_bound _ (holes_size hu) fun S hS => ?_
  simpa only [abs_neg,abs_mul,abs_pow,abs_one,one_pow,one_mul] using hf S hS x

variable [Fintype X]

theorem rebuild_expect (p : Law X) (u : X → B) (F : Flags d → X → ℝ) :
    expect p u (rebuild F) = rebuild (fun S => expect p u (F S)) := by
  let L : (X → ℝ) →+ (X → ℝ) := AddMonoidHom.mk' (expect p u)
    (fun f g => funext (expect_add p u f g))
  change L (rebuild F) = rebuild (fun S => L (F S))
  simp only [rebuild,map_sum,map_neg,map_zsmul]

theorem Moment.rebuild {p : Law X} {F : Flags d → X → ℝ} {G : Flags d → A → ℝ}
    (π : X → A) (hu : Fibre.Budget P d) (hk : 0 < k) (hf : Degree d F)
    (he : ∀ S ∈ holes d, Moment p k (P.err i) (fun x => F S x - G S (π x))) :
    Moment p k (P.err (i+1)) (fun x => F ∅ x - Balance.rebuild G (π x)) := by
  rw [rebuild_eq hf]
  simp only [rebuild_apply,← sum_sub_distrib]
  refine Moment.total _ hk (holes_size hu) fun S hs => (he S hs).dom fun x => ?_
  rw [neg_sub_neg,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_sub_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
