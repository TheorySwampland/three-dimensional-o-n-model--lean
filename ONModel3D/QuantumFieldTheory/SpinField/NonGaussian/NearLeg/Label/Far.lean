module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Price
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Free

/-! The separated odd charge estimate with one designated remote
endpoint. Both the multiplicative separation and the constant are
fixed before the external scales. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label

open MeasureTheory Mirror Bridge Bridge.Arm Dipole
open Dipole.Label (Far labels_append)
open Bridge.Occupation (SeparatedCharge)
open Qualification (amplitude)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a b : Site} {S : Finset Site}
    {W B : ℝ} {r l d : ℕ}

theorem short (hν : IsFreeBoundaryState betaChi ν) (m l : ℕ) (hw : 0 ≤ W)
    (hg : ∀ z ∈ S, twoPoint ν (b-z) ≤ W) :
    SeparatedCharge ν a b S m l (2*m*W) := by
  intro X Y hm _ hs _
  let p := (labels X / labels Y)^2 * (evaluation a * evaluation b)
  have he : p / 1 = evaluation b * labels (a::(X++X)) / labels (Y++Y) := by
    simp only [p,div_one,labels_cons,labels_append,sq]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  have h := corr_leg hν p 1 b _ _ he
  rw [corr_one,mul_one] at h
  refine h.trans ((legSum_mono (g := fun _ => W) ?_).trans ?_)
  · intro z hz
    rw [one_mul,corr_dipole hν]
    have hy := (List.mem_append.mp hz).elim id id
    exact (mul_le_of_le_one_left (Threshold.twoPoint_nonneg hν _) (corr_le_one _ _)).trans
      (hg z (hs z (List.mem_append_right X hy)))
  · rw [legSum_const,List.length_append]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : Y.length+Y.length ≤ 2*m)) hw

theorem initial {X Y : List Site} {T : Set Site} (h : Location T a b d r)
    (ha : ∀ x ∈ T, Far (2*r) a x) (hs : ∀ z ∈ X++Y, z ∈ T) (hn : (X++Y).Nodup) :
    Layout h.domain X Y [a,b] [] := by
  have hw (x) (hx : x ∈ T) (u) (hu : u ∈ [a,b]) : ¬ zone r x u := by
    intro hz
    have hfar : Far (2*r) u x := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl
      · exact ha x hx
      · exact h.right x hx
    exact far_ne h.pos (hz.boundary hfar) rfl
  have hp (x) (hx : x ∈ X) := hs x (List.mem_append_left Y hx)
  have hq (x) (hx : x ∈ Y) := hs x (List.mem_append_right X hx)
  refine ⟨hn,⟨hp,fun x hx => hw x (hp x hx),by simp⟩,⟨hq,by simp,?_⟩,?_,by simp,by simp⟩
  · exact fun y hy hu => hw y (hq y hy) y hu (.inl rfl)
  · intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    exact hu.elim (fun h => .inr (.inl h)) (fun h => .inl h)

theorem separated (hν : IsFreeBoundaryState betaChi ν) (m : ℕ) :
    ∃ (L : ℕ) (K : ℝ), 3 ≤ L ∧ 0 < K ∧ ∀ {r l : ℕ} {a b : Site} {S : Finset Site}
      {W B : ℝ}, 0 < r → L*r ≤ l → a ≠ b → (∀ x ∈ S, Far (2*r) a x) →
      (∀ x ∈ S, Far (2*r) b x) → 0 ≤ W → amplitude ν (r/4) ≤ B →
      (∀ z ∈ localSites (↑S) a r, twoPoint ν (b-z) ≤ W) →
      (∀ x ∈ S, ∀ t, fourPoint ν x x b (tip r t x) ≤ B * W) →
      SeparatedCharge ν a b S m l (K * B^m * W) := by
  obtain ⟨C,hC,hc⟩ := odd_estimate m
  obtain ⟨δ,hδ,h₁,hl⟩ := pad_lower hν m
  obtain ⟨d,hd,hdrop⟩ := Qualification.fixed_axial_drop hν (inv_pos.mpr hδ)
  have hp := zero_lt_one.trans_le hC
  refine ⟨d+2,C * 9^m,by omega,by positivity,?_⟩
  intro r l a b S W B hr hrl hab ha hb hw hB hg hf X Y hm he hs ht
  have hl' : 0 < l := lt_of_lt_of_le (by positivity) hrl
  have hn : (X++Y).Nodup := ht.imp (fun h => far_ne hl' h)
  let T : Set Site := {z | z ∈ X++Y}
  have hT : T ⊆ ↑S := fun _ hx => hs _ hx
  have h : Location T a b (d*r) r := by
    refine ⟨hr,Nat.le_mul_of_pos_left _ hd,hab,?_,fun x hx _ hz _ => hz.boundary (ha x (hT hx)),
      fun x hx => hb x (hT hx)⟩
    intro x hx y hy hne
    have : Std.Symm (Far l) := ⟨fun _ _ => Far.symm⟩
    have hu : Far l x y := ht.set_pairwise hx hy hne
    exact hu.mono (by rwa [← Nat.add_mul])
  have hδ' : Threshold.axial ν (d*r) ≤ δ * Threshold.axial ν r :=
    (inv_mul_le_iff₀ hδ).mp (hdrop r hr)
  have hsub : localSites T a r ⊆ localSites ↑S a r := by
    rintro z (hz|⟨u,hu,he⟩)
    · exact .inl hz
    · exact .inr ⟨u,hT hu,he⟩
  have e := h.estimate hν hB hw (fun z hz => hg z (hsub hz))
    (fun x hx => hf x (hT hx)) h₁ hδ' hl
  refine (hc hν e X Y a b hm he (initial h (fun x hx => ha x (hT hx)) (fun _ hz => hz) hn)).trans_eq ?_
  rw [fee,fee,ite_eq_right hab,ite_eq_left rfl]
  have ht' := rate_pos hν r
  rw [mul_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label
end
