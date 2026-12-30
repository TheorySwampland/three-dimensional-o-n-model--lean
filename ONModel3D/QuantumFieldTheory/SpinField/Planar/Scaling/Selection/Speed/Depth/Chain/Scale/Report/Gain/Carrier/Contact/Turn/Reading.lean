module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Turn.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Slope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Cell
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import ONModel3D.StatisticalMechanics.PhaseDiagram.Secant
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The averaged reading does not change under the cube group and the
rotations of the spins. Reflections are known, so permutations of the
axes and rotations of the spins remain. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation axisReflection)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- Permutation of the axes. -/
private def axes (π : Equiv.Perm (Fin 3)) : Equiv.Perm Site := (Equiv.arrowCongr π (Equiv.refl ℤ)).symm

private theorem axes_apply (π : Equiv.Perm (Fin 3)) (x : Site) (j : Fin 3) : axes π x j = x (π j) := rfl

private theorem axes_target (π : Equiv.Perm (Fin 3)) (e : Site × Fin 3) :
    axes π (target e) = target (axes π e.1,π.symm e.2) := by
  funext j
  change (e.1 + Pi.single e.2 1 : Site) (π j) = (axes π e.1 + Pi.single (π.symm e.2) 1 : Site) j
  rw [Pi.add_apply,Pi.add_apply,axes_apply]
  refine congrArg (_ + ·) ?_
  by_cases h : π j = e.2
  · rw [h,Pi.single_eq_same,show j = π.symm e.2 from (Equiv.eq_symm_apply π).mpr h,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne fun hj => h ((Equiv.eq_symm_apply π).mp hj)]

private theorem logZ_axes (π : Equiv.Perm (Fin 3)) {B B' : Finset Site} (h : ∀ x, axes π x ∈ B' ↔ x ∈ B)
    (σ : Ω) : logZ B (σ ∘ axes π) = logZ B' σ := by
  let e : ↥B ≃ ↥B' := (axes π).subtypeEquiv fun x => (h x).symm
  have hf (η : Pattern 2 B') : fillRegion B (σ ∘ axes π) (η ∘ e) = fillRegion B' σ η ∘ axes π := by
    funext x
    by_cases hx : x ∈ B
    · simp only [fillRegion,Function.comp_apply,dite_eq_left hx,dite_eq_left ((h x).mpr hx)]
      rfl
    · simp only [fillRegion,Function.comp_apply,dite_eq_right hx,dite_eq_right (mt (h x).mp hx)]
  let E : Site × Fin 3 ≃ Site × Fin 3 := Equiv.prodCongr (axes π) π.symm
  have hb (τ : Ω) : Pressure.energy 2 (incidentBonds B) (τ ∘ axes π) = Pressure.energy 2 (incidentBonds B') τ := by
    rw [Pressure.energy_apply,Pressure.energy_apply]
    refine sum_equiv E (fun d => ?_) fun d _ => ?_
    · rw [mem_incident,mem_incident]
      change _ ↔ axes π d.1 ∈ B' ∨ target (axes π d.1,π.symm d.2) ∈ B'
      rw [← axes_target,h,h]
    · change bondValue 2 d (τ ∘ axes π) = bondValue 2 (axes π d.1,π.symm d.2) τ
      rw [bondValue_apply,bondValue_apply,← axes_target]
      rfl
  unfold logZ
  refine congrArg Real.log ?_
  refine (integral_spinProduct_reindex e fun η => ONModel3D.weight betaChi B (fun x => ((σ ∘ axes π) x).val) η).symm.trans ?_
  refine integral_congr_ae (.of_forall fun η => ?_)
  change ONModel3D.weight betaChi B (fun x => ((σ ∘ axes π) x).val) (η ∘ e) = ONModel3D.weight betaChi B' (fun x => (σ x).val) η
  rw [Pressure.weight_energy,Pressure.weight_energy,hf,hb]

private theorem logZ_rotate (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (B : Finset Site) (σ : Ω) :
    logZ B (rotateConfig U σ) = logZ B σ := by
  unfold logZ
  refine congrArg Real.log ?_
  have h := (rotatePattern_measurePreserving U B).integral_comp (rotatePattern U B).measurableEmbedding
    fun η => ONModel3D.weight betaChi B (U ∘ fun x => (σ x).val) η
  refine Eq.trans h.symm (integral_congr_ae (.of_forall fun η => ?_))
  exact rotate_weight U betaChi B (fun x => (σ x).val) η

private theorem corner_axes (s : ℕ) (π : Equiv.Perm (Fin 3)) (e : Fin 3 → Bool) (l : Site) (σ : Ω) :
    corner s e l (σ ∘ axes π) = corner s (e ∘ π) (l ∘ π) σ := by
  unfold corner
  refine Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl Bool)).symm _ _ fun h => ?_
  refine congrArg₂ (· * ·) ?_ (logZ_axes π (fun x => ?_) σ)
  · exact (Fintype.prod_equiv π (fun j => if h (π j) then (-1:ℝ) else 1) _ fun j => rfl).symm
  · simp only [cuboid,Fintype.mem_piFinset]
    refine ⟨fun H j => ?_,fun H j => H (π j)⟩
    have h₁ := H (π.symm j)
    change x (π (π.symm j)) ∈ Ioo (edge s (e (π (π.symm j))) (h (π (π.symm j))) (l (π (π.symm j)))).1
      (edge s (e (π (π.symm j))) (h (π (π.symm j))) (l (π (π.symm j)))).2 at h₁
    rwa [Equiv.apply_symm_apply] at h₁

private def spun (π : Equiv.Perm (Fin 3)) (m : ℕ) : ↥(box m) ≃ ↥(box m) :=
  (axes π).subtypeEquiv fun x => by
    rw [Pressure.box_mem_iff,Pressure.box_mem_iff]
    exact (Equiv.forall_congr_left π.symm).trans (by simp only [Equiv.symm_symm]; rfl)

private theorem reading_axes (m : ℕ) (π : Equiv.Perm (Fin 3)) (σ : Ω) : reading m (σ ∘ axes π) = reading m σ := by
  have hs (g : Fin 3 → Bool) (u v w : ↥(box m)) : start m g u v w ∘ π =
      start m (g ∘ π) (spun π m u) (spun π m v) (spun π m w) := rfl
  let E : (Fin 3 → Bool) ≃ (Fin 3 → Bool) := (Equiv.arrowCongr π (Equiv.refl Bool)).symm
  unfold reading
  refine congrArg₂ (· * ·) rfl ?_
  refine Fintype.sum_equiv E _ _ fun e => Fintype.sum_equiv E _ _ fun g => ?_
  refine Fintype.sum_equiv (spun π m) _ _ fun u => Fintype.sum_equiv (spun π m) _ _ fun v =>
    Fintype.sum_equiv (spun π m) _ _ fun w => ?_
  rw [corner_axes,hs]
  rfl

private theorem reading_signs (m : ℕ) {ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (σ : Ω) :
    reading m (σ ∘ fun x i => ε i * x i) = reading m σ := by
  let r (i : Fin 3) (σ : Ω) : Ω := if ε i = 1 then σ else σ ∘ axisReflection i 0
  have hr (i : Fin 3) (σ : Ω) : reading m (r i σ) = reading m σ := by
    simp only [r]
    split_ifs
    · rfl
    · exact Pinned.reading_reflect m i σ
  have he : (σ ∘ fun x i => ε i * x i) = r 2 (r 1 (r 0 σ)) := by
    funext x
    have h (i : Fin 3) (τ : Ω) (x : Site) : r i τ x = τ (Function.update x i (ε i * x i)) := by
      simp only [r]
      split_ifs with hi
      · rw [hi,one_mul,Function.update_eq_self]
      · rw [(hε i).resolve_left hi,neg_one_mul]
        exact congrArg τ (by rw [axisReflection,zero_sub])
    rw [h,h,h]
    refine congrArg σ (funext fun j => ?_)
    fin_cases j <;> simp
  rw [he,hr,hr,hr]

/-- Invariance under the whole group. -/
theorem reading_turn (m : ℕ) (g : Group3) (σ : Ω) : reading m (turn g σ) = reading m σ := by
  have h₁ (σ : Ω) (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) : reading m (rotateConfig U σ) = reading m σ := by
    simp only [reading,corner,logZ_rotate]
  rw [turn,h₁,site_signed]
  let u := (g.1⁻¹)⁻¹
  let ε (i : Fin 3) : ℤ := if u.flip i then -1 else 1
  have hε (i : Fin 3) : ε i = 1 ∨ ε i = -1 := by
    simp only [ε]
    split_ifs <;> simp
  have he : σ ∘ signedPermutation u.perm ε = (σ ∘ fun x i => ε i * x i) ∘ axes u.perm := rfl
  change reading m (σ ∘ signedPermutation u.perm ε) = _
  rw [he,reading_axes,reading_signs m hε]

theorem centred_turn (ν : ProbabilityMeasure Ω) (m : ℕ) (g : Group3) (σ : Ω) :
    centred ν m (turn g σ) = centred ν m σ := by
  rw [centred,centred,reading_turn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
