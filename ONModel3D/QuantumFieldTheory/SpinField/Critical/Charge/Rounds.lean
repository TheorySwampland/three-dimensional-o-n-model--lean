module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Shrink

/-! One round passes through a finite list of normal planes. The
invariants are inequalities between unnormalized integrals and volume,
so the same margins persist through every cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Plane (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  normals : Set E
  compact : IsCompact normals
  frame : ∃ u w : E, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪u,w⟫_ℝ = 0 ∧
    ∀ s t : ℝ, ‖s • u + t • w‖ = 1 → s • u + t • w ∈ normals

def Narrow (r : Scale E) (P : Plane E) (K L : Set E) : Prop :=
  ∃ v ∈ P.normals, ∃ x ∈ K, ∀ p ∈ L, ∀ q ∈ L,
    ⟪v,p⟫_ℝ ≤ (1-r.val) * ⟪v,q⟫_ℝ + r.val * ⟪v,x⟫_ℝ

theorem Narrow.mono {r : Scale E} {P : Plane E} {K K' L L' : Set E} (h : Narrow r P K L)
    (hk : K ⊆ K') (hl : L' ⊆ L) : Narrow r P K' L' := by
  obtain ⟨v,hv,x,hx,he⟩ := h
  exact ⟨v,hv,x,hk hx,fun p hp q hq => he p (hl hp) q (hl hq)⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {f g : E → ℝ} {δ : ℝ}

structure Retains (K : Set E) (f g : E → ℝ) (δ : ℝ) : Prop where
  body : Body K
  first : IntegrableOn f K
  second : IntegrableOn g K
  first_lower : δ * volume.real K ≤ ∫ x in K, f x
  second_lower : δ * volume.real K ≤ ∫ x in K, g x

theorem Retains.step (h : Retains K f g δ) (r : Scale E) (P : Plane E) :
    ∃ L ⊆ K, Retains L f g δ ∧ Narrow r P K L := by
  obtain ⟨u,w,hu,hw,huw,hplane⟩ := P.frame
  obtain ⟨v,b,⟨s,t,hv⟩,hn,hm,hf,hg⟩ := h.body.bisect h.first h.second hu hw huw
  have hsub : cut K v b ⊆ K := inter_subset_left
  refine ⟨_,hsub,⟨h.body.cut_body (hm.positive h.body),h.first.mono_set hsub,
    h.second.mono_set hsub,?_,?_⟩,v,?_,hm.width h.body r⟩
  · rw [show volume.real (cut K v b) = _ from hm,← hf,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.first_lower (by norm_num)
  · rw [show volume.real (cut K v b) = _ from hm,← mul_div_assoc]
    exact (div_le_div_of_nonneg_right h.second_lower (by norm_num)).trans hg
  · rw [hv] at hn ⊢
    exact hplane s t hn

variable {ι : Type}

theorem Retains.round (h : Retains K f g δ) (r : Scale E) (P : ι → Plane E)
    (S : Finset ι) : ∃ L ⊆ K, Retains L f g δ ∧ ∀ i ∈ S, Narrow r (P i) K L := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨K,Subset.rfl,h,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨L,hl,hd,hp⟩ := ih
    obtain ⟨M,hm,hM,hq⟩ := hd.step r (P i)
    refine ⟨M,hm.trans hl,hM,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hq.mono hl Subset.rfl
    · exact (hp j hj).mono Subset.rfl hm

theorem Retains.sequence [Fintype ι] (h : Retains K f g δ) (r : Scale E) (P : ι → Plane E) :
    ∃ A : ℕ → Set E, A 0 = K ∧ Antitone A ∧ (∀ n, Retains (A n) f g δ) ∧
      ∀ n i, Narrow r (P i) (A n) (A (n+1)) := by
  let Space := {L : Set E // Retains L f g δ}
  have hx (s : Space) : ∃ t : Space, t.val ⊆ s.val ∧ ∀ i, Narrow r (P i) s.val t.val := by
    obtain ⟨L,hl,hL,hp⟩ := s.property.round r P Finset.univ
    exact ⟨⟨L,hL⟩,hl,fun i => hp i (Finset.mem_univ _)⟩
  choose advance hs hn using hx
  let S : ℕ → Space := Nat.rec ⟨K,h⟩ (fun _ s => advance s)
  exact ⟨fun n => (S n).val,rfl,antitone_nat_of_succ_le (fun n => hs (S n)),
    fun n => (S n).property,fun n => hn (S n)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
