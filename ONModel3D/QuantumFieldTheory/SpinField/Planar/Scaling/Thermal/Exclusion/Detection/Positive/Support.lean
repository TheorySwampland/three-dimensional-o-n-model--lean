module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Square

/-! Only the square and its nearest neighbours survive in the
quotient of the two folded weights. In particular the large
free cube in the definition introduces no distant spin queries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open CenterPlane (boxMirror boxMirror_flip boxMirror_side boxMirror_closed reflect_mem_box weight_stitch)
open Critical.Cut (box_subset)
open NonGaussian (betaChi)
open scoped InnerProductSpace

variable {h : ℕ}

private def Agree (h : ℕ) (σ τ : Config ↥(box (4*(2*h)))) : Prop :=
  ∀ x : ↥(box (4*(2*h))), x.val ∈ box (2*h) → σ x = τ x

variable {σ τ : Config ↥(box (4*(2*h)))}

private theorem on_square (h : ℕ) (x : ↥(square h)) :
    (embed h x).val ∈ box (2*h) :=
  box_subset (by omega : h ≤ 2*h) (Finset.mem_filter.mp x.property).1

private theorem Agree.folded (ha : Agree h σ τ) :
    Agree h (fold (cube h) σ) (fold (cube h) τ) := by
  intro x hx
  unfold fold
  split
  · exact ha _ ((reflect_mem_box 2 (2*h) x.val).mpr hx)
  · exact ha x hx

private theorem Agree.written (ha : Agree h σ τ) (x : Config ↥(square h)) :
    Agree h (overwrite (embed h) σ x) (overwrite (embed h) τ x) := by
  intro z hz
  by_cases ho : z ∈ Set.range (embed h)
  · obtain ⟨y,rfl⟩ := ho
    rw [overwrite_at,overwrite_at]
  · rw [overwrite_outside _ _ _ ho,overwrite_outside _ _ _ ho,ha z hz]

private theorem Agree.field_eq (ha : Agree h σ τ) (z : Site) (hz : z ∈ box (2*h)) :
    field (box (4*(2*h))) 0 σ z = field (box (4*(2*h))) 0 τ z := by
  have hm := box_subset (by omega : 2*h ≤ 4*(2*h)) hz
  rw [field,field,dite_eq_left hm,dite_eq_left hm,ha _ hz]

private theorem outside (x : Config ↥(square h)) (z : Site) (hz : z ∉ box h) :
    field (box (4*(2*h))) 0 (fold (cube h) (overwrite (embed h) σ x)) z =
    field (box (4*(2*h))) 0 (fold (cube h) σ) z := by
  have hn (u : ↥(box (4*(2*h)))) (hu : u.val ∉ box h) : u ∉ Set.range (embed h) := by
    rintro ⟨w,rfl⟩
    exact hu (Finset.mem_filter.mp w.property).1
  by_cases hm : z ∈ box (4*(2*h))
  · rw [field,field,dite_eq_left hm,dite_eq_left hm,fold,fold]
    split
    · rw [overwrite_outside _ _ _ (hn _ (mt (reflect_mem_box 2 h z).mp hz))]
    · rw [overwrite_outside _ _ _ (hn _ hz)]
  · simp only [field,dite_eq_right hm]

private theorem ratio (hh : 1 ≤ h) (ha : Agree h σ τ) (x : Config ↥(square h)) :
    energy h (fold (cube h) (overwrite (embed h) σ x)) / energy h (fold (cube h) σ) =
    energy h (fold (cube h) (overwrite (embed h) τ x)) / energy h (fold (cube h) τ) := by
  let B := box (4*(2*h))
  let E (ζ : Config ↥B) (f : LatticeBond) :=
    ⟪field B 0 ζ f.1, field B 0 ζ (target f)⟫_ℝ
  have ht (ζ : Config ↥B) :
      energy h ζ = Real.exp (betaChi * ∑ f ∈ incidentBonds B, E ζ f) := rfl
  rw [ht,ht,ht,ht,← Real.exp_sub,← Real.exp_sub,← mul_sub,← mul_sub,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine congrArg Real.exp (congrArg (betaChi * ·) (Finset.sum_congr rfl fun f _ => ?_))
  dsimp only [E]
  by_cases hf : f ∈ incidentBonds (box h)
  · have hS := (Critical.Activation.neighborhood_box h).trans (box_subset
      (by omega : h+1 ≤ 2*h))
    have hp := hS (endpoints_mem hf).1
    have hq := hS (endpoints_mem hf).2
    rw [ha.folded.field_eq _ hp,ha.folded.field_eq _ hq,
      (ha.written x).folded.field_eq _ hp,(ha.written x).folded.field_eq _ hq]
  · have hn := not_or.mp (mt mem_incident.mpr hf)
    rw [outside x _ hn.1,outside x _ hn.2,outside x _ hn.1,outside x _ hn.2,sub_self,sub_self]

private theorem amplitude_eq (hh : 1 ≤ h) (ha : Agree h σ τ) (x : Config ↥(square h)) :
    amplitude (cube h) (energy h) (overwrite (embed h) σ x) /
      amplitude (cube h) (energy h) σ =
    amplitude (cube h) (energy h) (overwrite (embed h) τ x) /
      amplitude (cube h) (energy h) τ := by
  exact (Real.sqrt_div (energy_pos h _).le _).symm.trans <|
    (congrArg Real.sqrt (ratio hh ha x)).trans (Real.sqrt_div (energy_pos h _).le _)

theorem read_depends (hh : 1 ≤ h) (K : Kernel ↥(square h)) :
    DependsOn (read h K) (box (2*h) : Set Site) := by
  intro σ τ ha
  have he : Agree h (project h σ) (project h τ) := fun x hx => ha _ hx
  have hu : project h σ ∘ embed h = project h τ ∘ embed h :=
    funext fun i => he _ (on_square h i)
  change cut (cube h) (embed h) (energy h) K (project h σ) =
    cut (cube h) (embed h) (energy h) K (project h τ)
  rw [cut,cut,Kernel.act,Kernel.act, ← integral_div, ← integral_div, hu]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [mul_div_assoc, amplitude_eq hh he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
