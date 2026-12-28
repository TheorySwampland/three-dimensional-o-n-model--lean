module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Outside

/-! The initial cut lies between heights minus one and one.
Outside this slab, every factor cancels in the folded weight ratio. Thus
one conditional expectation, at height one, suffices to determine
every reflected pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open CenterPlane (observed observed_mono observed_le boxMirror_flip)
open Stiffness.Markov (level)
open NonGaussian (betaChi)
open Transfer (plane)
open Wall (vacuum)
open scoped InnerProductSpace ProbabilityTheory

namespace Layer

variable {h : ℕ}

private def Within (σ τ : Config ↥(box (4*(2*h)))) :=
  ∀ x : ↥(box (4*(2*h))), -1 ≤ x.val 2 → x.val 2 ≤ 1 → σ x = τ x

private theorem flip_height (x : ↥(box (4*(2*h)))) : ((cube h).flip x).val 2 = -x.val 2 := by
  change Stiffness.Markov.mirror 2 0 x.val 2 = _
  rw [Stiffness.Markov.mirror_apply]
  omega

variable {σ τ : Config ↥(box (4*(2*h)))}

private theorem Within.written (e : Within σ τ) (v : Config ↥(square h)) :
    Within (overwrite (embed h) σ v) (overwrite (embed h) τ v) := by
  intro x hx hx'
  by_cases h' : x ∈ Set.range (embed h)
  · obtain ⟨u,rfl⟩ := h'
    rw [overwrite_at,overwrite_at]
  · rw [overwrite_outside _ _ _ h',overwrite_outside _ _ _ h',e _ hx hx']

private theorem Within.field_eq (e : Within σ τ) {x : Site} (hx : -1 ≤ x 2) (hx' : x 2 ≤ 1) :
    field (box (4*(2*h))) 0 (fold (cube h) σ) x = field (box (4*(2*h))) 0 (fold (cube h) τ) x := by
  by_cases hm : x ∈ box (4*(2*h))
  · rw [field,field,dite_eq_left hm,dite_eq_left hm,fold,fold]
    split
    · exact congrArg Subtype.val (e _ (by rw [flip_height]; exact neg_le_neg hx')
        (by rw [flip_height]; simpa using neg_le_neg hx))
    · exact congrArg Subtype.val (e _ hx hx')
  · simp only [field,dite_eq_right hm]

private theorem outside (v : Config ↥(square h)) {x : Site} (hx : x 2 ≠ 0) :
    field (box (4*(2*h))) 0 (fold (cube h) (overwrite (embed h) σ v)) x =
      field (box (4*(2*h))) 0 (fold (cube h) σ) x := by
  have hn (u : ↥(box (4*(2*h)))) (hu : u.val 2 ≠ 0) : u ∉ Set.range (embed h) := by
    rintro ⟨w,rfl⟩
    exact hu (Finset.mem_filter.mp w.property).2
  by_cases hm : x ∈ box (4*(2*h))
  · rw [field,field,dite_eq_left hm,dite_eq_left hm,fold,fold]
    split
    · rw [overwrite_outside _ _ _ (hn _ (by rw [flip_height]; exact neg_ne_zero.mpr hx))]
    · rw [overwrite_outside _ _ _ (hn _ hx)]
  · simp only [field,dite_eq_right hm]

private theorem ratio (e : Within σ τ) (v : Config ↥(square h)) :
    energy h (fold (cube h) (overwrite (embed h) σ v)) / energy h (fold (cube h) σ) =
    energy h (fold (cube h) (overwrite (embed h) τ v)) / energy h (fold (cube h) τ) := by
  let E (ζ : Config ↥(box (4*(2*h)))) (f : LatticeBond) :=
    ⟪field (box (4*(2*h))) 0 ζ f.1, field (box (4*(2*h))) 0 ζ (target f)⟫_ℝ
  have ht (ζ : Config ↥(box (4*(2*h)))) :
      energy h ζ = Real.exp (betaChi * ∑ f ∈ incidentBonds (box (4*(2*h))), E ζ f) := rfl
  rw [ht,ht,ht,ht,← Real.exp_sub,← Real.exp_sub,← mul_sub,← mul_sub,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine congrArg Real.exp (congrArg (betaChi * ·) (Finset.sum_congr rfl fun f _ => ?_))
  dsimp only [E]
  by_cases hf : f.1 2 = 0 ∨ target f 2 = 0
  · have hh : target f 2 = f.1 2 + 1 ∨ target f 2 = f.1 2 := by
      by_cases hj : f.2 = 2
      · simp [target,hj]
      · simp [target,Pi.single_eq_of_ne (Ne.symm hj)]
    have hp : -1 ≤ f.1 2 := by omega
    have hp' : f.1 2 ≤ 1 := by omega
    have hq : -1 ≤ target f 2 := by omega
    have hq' : target f 2 ≤ 1 := by omega
    rw [e.field_eq hp hp',e.field_eq hq hq',(e.written v).field_eq hp hp',
      (e.written v).field_eq hq hq']
  · obtain ⟨hp,hq⟩ := not_or.mp hf
    rw [outside v hp,outside v hq,outside v hp,outside v hq,sub_self,sub_self]

private theorem amplitude_eq (e : Within σ τ) (v : Config ↥(square h)) :
    amplitude (cube h) (energy h) (overwrite (embed h) σ v) /
      amplitude (cube h) (energy h) σ =
    amplitude (cube h) (energy h) (overwrite (embed h) τ v) /
      amplitude (cube h) (energy h) τ := by
  exact (Real.sqrt_div (energy_pos h _).le _).symm.trans <|
    (congrArg Real.sqrt (ratio e v)).trans (Real.sqrt_div (energy_pos h _).le _)

theorem lower_one (K : Kernel ↥(square h)) :
    DependsOn (read h K) (Stiffness.Markov.lower 2 1) := by
  intro σ τ e
  have he : Within (project h σ) (project h τ) := fun x _ hx => e _ hx
  have hu : project h σ ∘ embed h = project h τ ∘ embed h := by
    funext x
    have hz : (embed h x).val 2 = 0 := (Finset.mem_filter.mp x.property).2
    exact he _ (by rw [hz]; norm_num) (by rw [hz]; norm_num)
  change cut (cube h) (embed h) (energy h) K (project h σ) =
    cut (cube h) (embed h) (energy h) K (project h τ)
  rw [cut,cut,Kernel.act,Kernel.act,← integral_div,← integral_div,hu]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [mul_div_assoc,amplitude_eq he]

theorem conditional {K : Kernel ↥(square h)} {T : Square.Map h} (hT : Implements K T) :
    Stiffness.Markov.given Transfer.law (plane 1) (read h K) =ᵐ[vacuum] Stiffness.Markov.given Transfer.law (plane 1) (Square.wall T) := by
  have hsub : plane 1 ⊆ (square h : Set Site)ᶜ := by
    intro x hx h'
    have he := (Finset.mem_filter.mp h').2
    change x 2 = ↑(1:ℕ) at hx
    omega
  have he : ⇑(Wall.predict (square h) (read h K)) =ᵐ[vacuum]
      vacuum[⇑(read h K) | observed 2 (square h : Set Site)ᶜ] :=
    Critical.Tail.Joining.resample_condExp (XY.freeState_gibbs betaChi) _ _
  rw [Square.prediction_eq hT] at he
  exact (condExp_condExp_of_le (observed_mono hsub) (observed_le 2 _)).symm.trans
    (condExp_congr_ae he.symm)

theorem pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →L[ℝ] H} (A : Transfer.Plane L) {x : H}
    {K : Kernel ↥(square h)} {T : Square.Map h} (hT : Implements K T)
    (he : Stiffness.Markov.given Transfer.law (plane 1) (Square.wall T) =ᵐ[vacuum] Transfer.atPlane 1 (A.value (L x)))
    {p : ℕ} (hp : 1 ≤ p) : Mixing.reflection (read h K) (read h K) p = ‖(L ^ p) x‖^2 := by
  refine A.propagate (x := x) (lower_one K) ?_ hp
  rw [pow_one]
  exact (conditional hT).trans he

end Layer
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
