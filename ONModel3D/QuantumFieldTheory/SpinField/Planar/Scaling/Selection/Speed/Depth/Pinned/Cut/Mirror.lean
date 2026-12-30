module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Cut.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Outer
import all ONModel3D.StatisticalMechanics.FiniteDLR
public import ONModel3D.StatisticalMechanics.CenterPlane.Cubic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Supports and symmetries of the partition function of a box and of the
reading of a sheet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Finset StatisticalMechanics NonGaussian
open Chain.Scale.Report.Gain.Carrier (logZ cuboid logZ_shift move_cuboid)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Slab (turn)
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum (along along_time)
open scoped InnerProductSpace
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {s : ℕ} {t i : Fin 3} {k a b τ : ℤ} {B : Finset Site} {x : Site} {u v : Bool}

private theorem mirror_mirror (i : Fin 3) (k : ℤ) (x : Site) : axisReflection i k (axisReflection i k x) = x := by
  funext j
  by_cases h : j = i <;> simp [axisReflection,h]

private theorem mirror_step (i : Fin 3) (k : ℤ) (x : Site) (l : Fin 3) (h : l ≠ i) :
    axisReflection i k (x + Pi.single l 1) = axisReflection i k x + Pi.single l 1 := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [axisReflection,Pi.single_eq_of_ne h.symm]
  · simp [axisReflection,hj]

private theorem mirror_back (i : Fin 3) (k : ℤ) (x : Site) :
    axisReflection i k (x + Pi.single i 1) + Pi.single i 1 = axisReflection i k x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [axisReflection,Pi.add_apply,Function.update_self,Pi.single_eq_same]
    ring
  · simp [axisReflection,hj]

/-- Image of a bond, always written with its lower end first. -/
private def flipped (i : Fin 3) (k : ℤ) (e : Site × Fin 3) : Site × Fin 3 :=
  if e.2 = i then (axisReflection i k (e.1 + Pi.single i 1),i) else (axisReflection i k e.1,e.2)

private theorem flipped_ends (i : Fin 3) (k : ℤ) (e : Site × Fin 3) :
    ((flipped i k e).1 = axisReflection i k (target e) ∧ target (flipped i k e) = axisReflection i k e.1) ∨
      ((flipped i k e).1 = axisReflection i k e.1 ∧ target (flipped i k e) = axisReflection i k (target e)) := by
  obtain ⟨x,l⟩ := e
  by_cases h : l = i
  · subst h
    left
    rw [flipped,ite_eq_left rfl]
    exact ⟨rfl,mirror_back l k x⟩
  · right
    rw [flipped,ite_eq_right h]
    exact ⟨rfl,(mirror_step i k x l h).symm⟩

private theorem flipped_flipped (i : Fin 3) (k : ℤ) (e : Site × Fin 3) : flipped i k (flipped i k e) = e := by
  obtain ⟨x,l⟩ := e
  by_cases h : l = i
  · subst h
    simp only [flipped,ite_true,mirror_back,mirror_mirror]
  · simp only [flipped,ite_eq_right h,mirror_mirror]

theorem logZ_mirror (h : ∀ x, axisReflection i k x ∈ B ↔ x ∈ B) (σ : Ω) : logZ B (σ ∘ axisReflection i k) = logZ B σ := by
  let ρ := axisReflection i k
  let J : ↥B ≃ ↥B := ⟨fun x => ⟨ρ x.val,(h _).mpr x.property⟩,fun x => ⟨ρ x.val,(h _).mpr x.property⟩,
    fun x => Subtype.ext (mirror_mirror ..),fun x => Subtype.ext (mirror_mirror ..)⟩
  have key (η : Pattern 2 B) : weight betaChi B (fun x => ((σ ∘ ρ) x).val) (η ∘ J) = weight betaChi B (fun x => (σ x).val) η := by
    let f := field B (fun x => (σ x).val) η
    have hf (x : Site) : field B (fun x => ((σ ∘ ρ) x).val) (η ∘ J) x = f (ρ x) := by
      by_cases hx : x ∈ B
      · simp only [f,field,dite_eq_left hx,dite_eq_left (show ρ x ∈ B from (h x).mpr hx)]
        rfl
      · simp only [f,field,dite_eq_right hx,dite_eq_right (show ρ x ∉ B from mt (h x).mp hx)]
        rfl
    change Real.exp (betaChi * ∑ e ∈ incidentBonds B, ⟪field B (fun x => ((σ ∘ ρ) x).val) (η ∘ J) e.1,
      field B (fun x => ((σ ∘ ρ) x).val) (η ∘ J) (target e)⟫_ℝ) = Real.exp (betaChi * ∑ e ∈ incidentBonds B, ⟪f e.1,f (target e)⟫_ℝ)
    refine congrArg Real.exp (congrArg (betaChi * ·) ?_)
    have hm (e : Site × Fin 3) (he : e ∈ incidentBonds B) : flipped i k e ∈ incidentBonds B := by
      rw [mem_incident] at he ⊢
      rcases flipped_ends i k e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂,h,h]
      · exact he.symm
      · exact he
    refine sum_bij' (fun e _ => flipped i k e) (fun e _ => flipped i k e) hm hm (fun e _ => flipped_flipped ..)
      (fun e _ => flipped_flipped ..) fun e _ => ?_
    rw [hf,hf]
    rcases flipped_ends i k e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    exact real_inner_comm _ _
  refine congrArg Real.log ?_
  refine (PhaseDiagram.integral_spinProduct_reindex J (weight betaChi B fun x => ((σ ∘ ρ) x).val)).symm.trans ?_
  exact integral_congr_ae (.of_forall key)

theorem logZ_reads (B : Finset Site) : DependsOn (logZ B) (neighborhood B : Set Site) := fun σ τ h => by
  have hw := funext (PhaseDiagram.weight_eq_of_neighborhood h betaChi)
  simp only [logZ,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
