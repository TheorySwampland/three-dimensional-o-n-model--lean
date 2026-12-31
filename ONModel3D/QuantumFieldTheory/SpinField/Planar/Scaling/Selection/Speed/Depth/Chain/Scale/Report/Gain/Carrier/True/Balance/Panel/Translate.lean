module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Band

/-! A translated finite bulk differs from the larger bulk only by cells outside the common interior. -/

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

open StatisticalMechanics (mem_move)
variable {l₀ : ℕ} {F G : Word X N → ℝ}

theorem bulk_crop (f : Word X s → ℝ) (hw : StatisticalMechanics.move z (box n) ⊆ box N)
    (hn : m+s ≤ n) (x : Word X N) :
    bulk m f (crop hw x) = ∑ v ∈ StatisticalMechanics.move z (box m), placed f N v x := by
  rw [bulk,StatisticalMechanics.move,sum_map]
  exact sum_congr rfl fun v hv => congrFun (placed_crop hw (move_inside hv hn) f) x

theorem placed_smul (u : ℝ) (f : Word X s → ℝ) (N : ℕ) (v : Site) :
    placed (u • f) N v = u • placed f N v := by
  funext x
  simp only [placed,Pi.smul_apply,smul_eq_mul]
  split
  · rfl
  rw [mul_zero]

theorem bulk_smul (u : ℝ) (f : Word X s → ℝ) (a N : ℕ) :
    bulk a (u • f) = u • (bulk a f : Word X N → ℝ) := by
  funext x
  simp only [bulk,placed_smul,Pi.smul_apply,smul_eq_mul,mul_sum]

theorem bulk_crop_exterior (hw : StatisticalMechanics.move z (box n) ⊆ box N)
    (hz : z ∈ box r) (hn : m+s ≤ n) (hm : r+m ≤ a) (hl : r+(l+s) ≤ m)
    (ha : Within P a) (hf : ∀ x, |f x| ≤ P.H^i) :
    ∃ G : Word X N → ℝ, Outside l G ∧ (∀ x, |G x| ≤ P.H^(i+1)) ∧
      bulk a f = (bulk m f ∘ crop hw) + G := by
  let S := box a \ StatisticalMechanics.move z (box m)
  let G := fun x : Word X N => ∑ v ∈ S, placed f N v x
  have hs : (S.card:ℝ) ≤ P.H :=
    (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans ha.volume
  refine ⟨G,?_,fun x => P.sum_bound S hs (fun _ _ => placed_bound (P.pow_pos _).le hf _ _ x),?_⟩
  · intro x y e
    refine sum_congr rfl fun v hv => placed_outside f ?_ x y e
    intro h₀
    have he := add_inside (neg_inside hz) h₀ hl
    exact (mem_sdiff.mp hv).2 (by simpa only [add_neg_cancel_left] using ((mem_move z (-z+v)).mpr he))
  funext x
  rw [Pi.add_apply,Function.comp_apply,bulk_crop f hw hn,add_comm]
  exact (sum_sdiff (move_inside hz hm)).symm

theorem precise_bulk (h : Within P a) (hf : ∀ x, |f x| ≤ P.H^8) (hg : ∀ x, |G x| ≤ P.H^8)
    (x : Word X N) : |((bulk a f : Word X N → ℝ) + G) x| ≤ P.H^10 :=
  P.abs_add (bulk_bound h hf x) (hg x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
