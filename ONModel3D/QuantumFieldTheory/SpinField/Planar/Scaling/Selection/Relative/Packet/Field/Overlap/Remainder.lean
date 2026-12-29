module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Distinct

/-! At a fixed field, peel the nonroot output cells off the finite
mixture one by one. The score on the enlarged root window is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap

open Reference MeasureTheory Meet.Reading
open UniqueCFT.Report (Law)
open Finset
open scoped Classical


open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet
open Stress

variable {A : Type} [Fintype A] [Nonempty A] {r n : ℕ} {J : Channel (width r) A}


variable {S T : Finset Site}

omit [Nonempty A] in
private theorem separate_ports (hc : Mixing.Interior J) (h : J.support S ⊆ T)
    {l k : ↥S} (hl : l ≠ k) (a b : ↥J.cell) :
    port h l a ≠ port h k b := by
  intro he
  have hx : J.address l a = J.address k b := Subtype.ext (congrArg (fun x : ↥T => x.val) he)
  exact hl (congrArg Prod.fst ((Push.address hc S).injective (show
    Push.address hc S (l,a) = Push.address hc S (k,b) from hx)))

def chances (J : Channel (width r) A) (P : Site → Law A) (i : Site) :=
  (Law.array (fun j : ↥J.cell => P (width r • i + j.val))).bind J.rule

theorem remote (hc : Mixing.Interior J) (h : J.support S ⊆ T)
    (P : Site → Law A) (x : ↥S → A) (f : (↥T → A) → ℝ) (s : Finset ↥S)
    (hf : ∀ i ∈ s, ∀ y z, (∀ j ∉ Set.range (port h i), y j = z j) → f y = f z) :
    (Law.array (fun j : ↥T => P j.val)).mean (fun y =>
      f y * ∏ i ∈ s, (J.rule (y ∘ port h i)).mass (x i)) =
      (Law.array (fun j : ↥T => P j.val)).mean f * ∏ i ∈ s, (chances J P i.val).mass (x i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,mul_one]
  | @insert i s hi ih =>
    let G (y : ↥T → A) := f y * ∏ k ∈ s, (J.rule (y ∘ port h k)).mass (x k)
    have hg : ∀ y z, (∀ j ∉ Set.range (port h i), y j = z j) → G y = G z := by
      intro y z hy
      unfold G
      rw [hf i (mem_insert_self ..) y z hy]
      refine congrArg (_ * ·) (prod_congr rfl fun k hk => ?_)
      have hu : y ∘ port h k = z ∘ port h k := by
        funext a
        exact hy _ fun ⟨b,hb⟩ => separate_ports hc h (show i ≠ k from fun he => hi (he.symm ▸ hk)) b a hb
      rw [hu]
    simp_rw [prod_insert hi]
    have hmul (y : ↥T → A) : f y * ((J.rule (y ∘ port h i)).mass (x i) *
        ∏ k ∈ s, (J.rule (y ∘ port h k)).mass (x k)) =
        G y * (J.rule (y ∘ port h i)).mass (x i) :=
      (congrArg (f y * ·) (mul_comm _ _)).trans (mul_assoc ..).symm
    simp_rw [hmul]
    have h₁ := factor (fun j : ↥T => P j.val) (port h i) G
      (fun u => (J.rule u).mass (x i)) hg
    have h₂ := ih (fun k hk => hf k (mem_insert_of_mem hk))
    refine h₁.trans ?_
    rw [mul_comm ((chances J P i.val).mass (x i)),← mul_assoc]
    exact congrArg (fun c : ℝ => c * (chances J P i.val).mass (x i)) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap
end
