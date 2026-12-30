module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Plane.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Prior
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The averaged reading minus its mean. It reads a box of five cell widths
and does not change under a reflection of one coordinate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Finset StatisticalMechanics NonGaussian
open Stress.Fixed (IsBoundedObservable)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Chain.Scale.Report.Gain.Carrier (reading corner edge start cuboid logZ logZ_shift move_cuboid supported_reading)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {m s : ℕ} {i : Fin 3}

@[expose] noncomputable def level (ν : ProbabilityMeasure Ω) (m : ℕ) (σ : Ω) : ℝ := reading m σ - ∫ τ, reading m τ ∂ν.toMeasure

theorem level_local (ν : ProbabilityMeasure Ω) (m : ℕ) : Local (5*(2*m+1)) (level ν m) := by
  have h := supported_reading m
  refine ⟨⟨h.measurable.sub_const _,?_⟩,fun σ τ he => congrArg (· - _) (h.depends he)⟩
  obtain ⟨B,hB⟩ := h.bounded
  exact ⟨B+|∫ τ, reading m τ ∂ν.toMeasure|,fun σ => (abs_sub _ _).trans (add_le_add (hB σ) le_rfl)⟩

private theorem logZ_reflect (i : Fin 3) (a b : Site) (σ : Ω) : logZ (cuboid a b) (σ ∘ axisReflection i 0) =
    logZ (cuboid (Function.update a i (-b i)) (Function.update b i (-a i))) σ := by
  let k := a i + b i
  let v : Site := Pi.single i (-k)
  have h₁ : σ ∘ axisReflection i 0 = StatisticalMechanics.shift v σ ∘ axisReflection i k := by
    funext x
    refine congrArg σ (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [v,axisReflection,Function.update_self,Pi.add_apply,Pi.single_eq_same]
      ring
    · simp only [v,axisReflection,Function.update_of_ne hj,Pi.add_apply,Pi.single_eq_of_ne hj,zero_add]
  rw [h₁,logZ_mirror (k := k) (fun x => ?_),logZ_shift,move_cuboid]
  · refine congrArg (logZ · σ) (congrArg₂ cuboid (funext fun j => ?_) (funext fun j => ?_)) <;> by_cases hj : j = i
    · subst hj
      simp only [v,k,Pi.add_apply,Pi.single_eq_same,Function.update_self]
      ring
    · simp only [v,Pi.add_apply,Pi.single_eq_of_ne hj,zero_add,Function.update_of_ne hj]
    · subst hj
      simp only [v,k,Pi.add_apply,Pi.single_eq_same,Function.update_self]
      ring
    · simp only [v,Pi.add_apply,Pi.single_eq_of_ne hj,zero_add,Function.update_of_ne hj]
  · simp only [cuboid,Fintype.mem_piFinset,mem_Ioo]
    refine forall_congr' fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [axisReflection,Function.update_self,k]
      omega
    · simp only [axisReflection,Function.update_of_ne hj]

private theorem corner_reflect (s : ℕ) (i : Fin 3) (e : Fin 3 → Bool) (l : Site) (σ : Ω) :
    corner s e l (σ ∘ axisReflection i 0) = corner s (toggle i e) (Function.update l i (-l i-s)) σ := by
  refine sum_congr rfl fun h _ => congrArg (_ * ·) ((logZ_reflect i _ _ σ).trans ?_)
  refine congrArg (logZ · σ) (congrArg₂ cuboid (funext fun j => ?_) (funext fun j => ?_)) <;> by_cases hj : j = i
  · subst hj
    simp only [Function.update_self,toggle,edge]
    cases e j <;> cases h j <;> simp <;> ring
  · simp only [Function.update_of_ne hj,toggle]
  · subst hj
    simp only [Function.update_self,toggle,edge]
    cases e j <;> cases h j <;> simp <;> ring
  · simp only [Function.update_of_ne hj,toggle]

private def opposite (i : Fin 3) (u : ↥(box m)) : ↥(box m) :=
  ⟨Function.update u.val i (-u.val i),mem_box_iff.mpr fun j => by
    have h := mem_box_iff.mp u.property j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      omega
    · rwa [Function.update_of_ne hj]⟩

private theorem opposite_opposite (i : Fin 3) (u : ↥(box m)) : opposite i (opposite i u) = u := by
  refine Subtype.ext ?_
  simp [opposite]

private def flip (i : Fin 3) (q : Place m) : Place m :=
  (toggle i q.1,toggle i q.2.1,opposite i q.2.2.1,opposite i q.2.2.2.1,opposite i q.2.2.2.2)

private theorem flip_flip (i : Fin 3) (q : Place m) : flip i (flip i q) = q := by
  obtain ⟨e,g,u,v,w⟩ := q
  simp only [flip,toggle_toggle,opposite_opposite]
  rfl

private theorem flip_base (i : Fin 3) (q : Place m) : (flip i q).base = Function.update q.base i (-q.base i-(2*m+1 : ℕ)) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [flip,Place.base,start,opposite,toggle,Function.update_self]
    push_cast
    cases q.2.1 j <;> simp <;> ring
  · simp only [flip,Place.base,start,opposite,toggle,Function.update_of_ne hj]

theorem reading_reflect (m : ℕ) (i : Fin 3) (σ : Ω) : reading m (σ ∘ axisReflection i 0) = reading m σ := by
  rw [← readingMap_apply,← readingMap_apply]
  simp only [readingMap,ContinuousMap.smul_apply,ContinuousMap.sum_apply]
  refine congrArg _ ?_
  let J : Place m ≃ Place m := ⟨flip i,flip i,flip_flip i,flip_flip i⟩
  rw [← J.sum_comp fun q => cornerMap (2*m+1) q.1 q.base σ]
  refine sum_congr rfl fun q _ => ?_
  change corner (2*m+1) q.1 q.base (σ ∘ axisReflection i 0) = corner (2*m+1) (flip i q).1 (flip i q).base σ
  rw [corner_reflect,flip_base]
  rfl

theorem level_reflect (ν : ProbabilityMeasure Ω) (m : ℕ) (i : Fin 3) (σ : Ω) : level ν m (σ ∘ axisReflection i 0) = level ν m σ :=
  congrArg (· - _) (reading_reflect m i σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
