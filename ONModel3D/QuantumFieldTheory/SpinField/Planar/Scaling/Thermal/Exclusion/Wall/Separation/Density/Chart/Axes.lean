module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame

/-! A translated coordinate chart sends the selected face to level zero.
The two remaining directions measure distance from the slit and length along it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open StatisticalMechanics MeasureTheory Filter
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem two_axes {i k : Fin 3} (hik : i ≠ k) :
    ∃ π : Equiv.Perm (Fin 3), π 0 = i ∧ π 1 = k := by
  let a := Equiv.swap 0 i
  have ha : 0 ≠ a.symm k := by
    intro he
    apply hik
    rw [← show a 0 = i from Equiv.swap_apply_left ..,he,a.apply_symm_apply]
  refine ⟨(Equiv.swap 1 (a.symm k)).trans a,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (show (0:Fin 3) ≠ 1 by decide) ha]
    exact Equiv.swap_apply_left ..
  simp

def axes (π : Equiv.Perm (Fin 3)) : Site ≃ Site :=
  Equiv.arrowCongr π.symm (Equiv.refl ℤ)

theorem axes_apply (π : Equiv.Perm (Fin 3)) (x : Site) (i : Fin 3) : axes π x i = x (π i) :=
  rfl

theorem preserving (hν : IsFreeBoundaryState betaChi ν) (π : Equiv.Perm (Fin 3)) :
    MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ axes π) ν.toMeasure ν.toMeasure := by
  have h := (NonGaussian.Threshold.reflected hν).1.cubic π (fun _ => 1) (fun _ => Or.inl rfl)
  have he : axes π = QFTInfra.LatticeMaximalCorrelation.signedPermutation π (fun _ => 1) := by
    funext x j
    simp [axes_apply,QFTInfra.LatticeMaximalCorrelation.signedPermutation]
  rwa [he]

def center (a b : ℤ) : Site := ![-a,-b,0]

def locate (π : Equiv.Perm (Fin 3)) (a b : ℤ) (x : Site) := center a b + axes π x

def localSet (π : Equiv.Perm (Fin 3)) (a b : ℤ) (D : Finset Site) :=
  move (center a b) (D.map (axes π).toEmbedding)

theorem mem_local (π : Equiv.Perm (Fin 3)) (a b : ℤ) (x : Site) (D : Finset Site) :
    locate π a b x ∈ localSet π a b D ↔ x ∈ D := by
  rw [localSet,locate,mem_move]
  exact Finset.mem_map' (axes π).toEmbedding

theorem chart_onto (π : Equiv.Perm (Fin 3)) (a b : ℤ) :
    Function.Surjective (locate π a b) :=
  (Equiv.addLeft (center a b)).surjective.comp (axes π).surjective

theorem chart_distance (π : Equiv.Perm (Fin 3)) (a b : ℤ) (x y : Site) :
    ‖locate π a b x - locate π a b y‖ = ‖x-y‖ := by
  rw [locate,locate,add_sub_add_left_eq_sub]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun j => norm_le_pi_norm (x-y) (π j)) ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  simpa only [Pi.sub_apply,axes_apply,π.apply_symm_apply] using
    norm_le_pi_norm (axes π x - axes π y) (π.symm j)

theorem locate_cmi (hν : IsFreeBoundaryState betaChi ν) (π : Equiv.Perm (Fin 3))
    (a b : ℤ) (J P Q : Finset Site) :
    Layer.cmi ν (localSet π a b J) (localSet π a b P) (localSet π a b Q) =
      Layer.cmi ν J P Q := by
  rw [localSet,localSet,localSet,Centered.translated_cmi hν]
  exact axes_cmi hν (preserving hν π) (preserving hν π.symm) J P Q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
