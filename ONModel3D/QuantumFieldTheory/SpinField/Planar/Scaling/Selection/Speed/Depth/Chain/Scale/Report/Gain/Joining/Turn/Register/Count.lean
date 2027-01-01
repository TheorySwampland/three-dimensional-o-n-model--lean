module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Connected
import Mathlib.Tactic.Positivity

/-! Count every unmarked packet once at a prescribed parent even
if several different assignments can send it there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}


open Precision.Count (site one_le_constant)
open Acceleration.Register (constant box_one constant_one)

def admissible (m : ℕ) (H : ℝ) (y : Site) (n : ℕ) :=
  (region m H y n).powerset.powerset.filter
    (fun D => (∃ a : Mark D, Cluster m H a ∧ y ∈ output m a) ∧ size D = n)

theorem mem_admissible : D ∈ admissible m H y n ↔
    (∃ a : Mark D, Cluster m H a ∧ y ∈ output m a) ∧ size D = n := by
  refine ⟨fun h => (mem_filter.mp h).2,fun hh => mem_filter.mpr ⟨?_,hh⟩⟩
  obtain ⟨⟨a,hc,hy⟩,he⟩ := hh
  rw [← he]
  exact mem_powerset.mpr fun X hX => mem_powerset.mpr
    ((Register.subset_support hX).trans (hc.bounded hy))

theorem rooted {S : Finset (Finset (Finset Site))}
    (h : ∀ D ∈ S, (∃ a : Mark D, Cluster m H a) ∧ x ∈ support D ∧ size D = n) :
    (S.card:ℝ) ≤ Precision.Count.constant (span m H)^n := by
  have he : Set.InjOn support (S : Set (Finset (Finset Site))) := by
    intro D hD E hE hh
    exact (h _ hD).1.choose_spec.1.unique (h _ hE).1.choose_spec.1 hh
  rw [← card_image_of_injOn he]
  apply site (x := x)
  intro X hX
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hX
  obtain ⟨⟨_,hc⟩,hx,hn⟩ := h D hD
  exact ⟨hx,hc.input,hc.1.support_card.trans hn⟩

theorem admissible_card (m : ℕ) (H : ℝ) (y : Site) (n : ℕ) :
    ((admissible m H y n).card:ℝ) ≤ constant m H ^ n := by
  let S := admissible m H y n
  by_cases hs : S.Nonempty
  · obtain ⟨D,hD⟩ := hs
    obtain ⟨⟨_,hc,hy⟩,he⟩ := mem_admissible.mp hD
    have hn : n ≠ 0 := (hc.1.support_card.trans he) ▸ (card_pos.mpr hc.input.1).ne'
    let A := fun x => S.filter (fun D => x ∈ support D)
    let T := Block.tile 0 m y
    have hA (x : Site) : ((A x).card:ℝ) ≤ Precision.Count.constant (span m H)^n := by
      apply rooted (x := x)
      intro E hE
      obtain ⟨hE,hx⟩ := mem_filter.mp hE
      obtain ⟨⟨a,he,_⟩,hn⟩ := mem_admissible.mp hE
      exact ⟨⟨a,he⟩,hx,hn⟩
    have ht : T.card = (box m).card := by
      unfold T
      rw [Block.tile,StatisticalMechanics.move,card_map]
    have hu : S ⊆ T.biUnion A := by
      intro E hE
      obtain ⟨⟨_,_,hy⟩,_⟩ := mem_admissible.mp hE
      obtain ⟨x,hx,ht⟩ := root hy
      exact mem_biUnion.mpr ⟨x,ht,mem_filter.mpr ⟨hE,hx⟩⟩
    have hv := (card_le_card hu).trans card_biUnion_le
    refine (Nat.cast_le (α := ℝ) |>.mpr hv).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (fun x (_ : x ∈ T) => hA x)).trans ?_
    rw [sum_const,nsmul_eq_mul,ht,constant,mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (box_one m) hn)
      (pow_nonneg (zero_le_one.trans (one_le_constant _)) _)
  rw [show admissible m H y n = ∅ from not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  exact pow_nonneg (zero_le_one.trans (constant_one _ _)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
