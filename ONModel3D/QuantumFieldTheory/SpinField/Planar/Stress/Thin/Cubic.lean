module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

import all ONModel3D.StatisticalMechanics.CenterPlane.BoxMirror

/-! # Cubic covariance of block densities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open OrderedPhase.Wall
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s r : ℕ} {i j : Site}

namespace Field

theorem mass_cubic {θ : Site → Site} {D S T : Finset Site}
    (hb : MapsBonds θ) (hi : Function.Bijective θ)
    (hd : Stable θ D) (hs : Stable θ S) (ht : Stable θ T)
    (t : Circle) (σ : SpinConfiguration 2) : mass D S T t (σ ∘ θ) = mass D S T t σ := by
  have ha (η : Pattern 2 D) :
      applyPins D S T t (σ ∘ θ) (η ∘ restrictSite hi hd) =
        (applyPins D S T t σ η) ∘ restrictSite hi hd := by
    funext j
    simp only [Function.comp_apply,applyPins,
      show (restrictSite hi hd j).val = θ j.val from rfl,hs _,ht _]
  refine Eq.trans (integral_spinProduct_reindex (restrictSite hi hd)
    (fun η : Pattern 2 D => ONModel3D.weight betaChi D 0 (applyPins D S T t (σ ∘ θ) η))).symm ?_
  refine integral_congr_ae (.of_forall fun η => ?_)
  dsimp only
  rw [ha, CenterPlane.weight_energy (exterior 0 0), CenterPlane.weight_energy (exterior 0 0),
    energy_comp _ hb hi hd,energy_comp _ hb hi hd]

end Field

theorem H_zero_cubic (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (σ : SpinConfiguration 2) : H ν s 0 (σ ∘ signedPermutation π ε) = H ν s 0 σ := by
  let θ := signedPermutation π ε
  have hb : MapsBonds θ := signedPermutation_mapsBonds π ε hε
  have hi : Function.Bijective θ := signedPermutation_bijective π ε hε
  have hs (r : ℕ) : Stable θ (box r) := signedPermutation_stable π ε hε r
  have hw : Stable θ (cubeWall (5*s)) := by
    intro x
    simp only [cubeWall, Finset.mem_sdiff,hs _ _]
  have he : Stable θ ∅ := by intro x; simp
  simp only [H, center_zero,block_zero,pin,Field.raw,outer,wall,move_zero]
  rw [Field.mass_cubic hb hi (hs _) (hs _) hw,Field.mass_cubic hb hi (hs _) he hw]

theorem H_cubic (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) (i : Site)
    (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (σ : SpinConfiguration 2) :
    H ν s i (σ ∘ signedPermutation π ε) = H ν s (signedPermutation π ε i) σ := by
  have he : shift (center s i) (σ ∘ signedPermutation π ε) =
      shift (center s (signedPermutation π ε i)) σ ∘ signedPermutation π ε := by
    funext x
    simp only [shift,Function.comp_apply]
    congr 1
    funext j
    simp only [signedPermutation,center,Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    ring
  rw [H_origin hν s i,he,H_zero_cubic _ _ _ _ hε,H_origin hν s (signedPermutation π ε i)]

theorem H_zero_mirror (ν : ProbabilityMeasure (SpinConfiguration 2))
    (s : ℕ) (n : Normal) (σ : SpinConfiguration 2) :
    H ν s 0 (σ ∘ n.mirror 0) = H ν s 0 σ := by
  obtain ⟨π,b,hb⟩ := mirror_signedPermutation n
  rw [hb]
  exact H_zero_cubic ν s π (direction ∘ b)
    (fun i => by cases hi : b i <;> simp [hi,direction]) σ

theorem H_mirror (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) (i : Site)
    (n : Normal) (k : ℤ) (σ : SpinConfiguration 2) :
    H ν s i (σ ∘ n.mirror (↑(64*s : ℕ) * k)) = H ν s (n.mirror k i) σ := by
  have he : shift (center s i) (σ ∘ n.mirror (↑(64*s : ℕ) * k)) =
      shift (center s (n.mirror k i)) σ ∘ n.mirror 0 := by
    funext x
    simp only [shift,Function.comp_apply]
    congr 1
    simp only [Normal.mirror,center,map_add,map_nsmul]
    funext j
    simp only [Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul,zsmul_eq_mul,Int.cast_id]
    ring
  rw [H_origin hν s i,he,H_zero_mirror,H_origin hν s (n.mirror k i)]

theorem D_cubic (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) (i : Site)
    (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    D ν s (signedPermutation π ε i) = D ν s i := by
  let θ := signedPermutation π ε
  have ht : MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ θ)
      ν.toMeasure ν.toMeasure := (Threshold.reflected hν).1.cubic π ε hε
  have he : MeasurableEmbedding (fun σ : SpinConfiguration 2 => σ ∘ θ) := by
    refine (continuous_pi (fun i => continuous_apply (θ i))).measurableEmbedding ?_
    intro x y hxy
    funext v
    obtain ⟨u,rfl⟩ := (signedPermutation_bijective π ε hε).surjective v
    exact congrFun hxy u
  unfold D
  conv_rhs => rw [← ht.integral_comp he]
  simp only [θ,H_zero_cubic _ _ _ _ hε,H_cubic hν _ _ _ _ hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
