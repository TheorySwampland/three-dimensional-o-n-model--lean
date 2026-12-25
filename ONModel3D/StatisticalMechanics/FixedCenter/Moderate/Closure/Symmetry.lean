module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Family

/-! All planes of two coordinates have the same pressure increase and the same
gain, moderate.md, section 8, item 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure

open MeasureTheory LeeYang PhaseDiagram
open Large (action twist torusGain contact wedge)
open Large.Charge (rotateLayer rotateLayer_apply rotateLayer_preserving mean_rotated
  exists_permutation)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]

/-- A rotation which moves one plane of coordinates to another. -/
theorem exists_rotation {i j a b : Fin N} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, ∀ x, U x a = x i ∧ U x b = x j := by
  obtain ⟨π, hi, hj⟩ := exists_permutation hij hab
  refine ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π, fun x => ?_⟩
  have hU (c : Fin N) : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π x (π c) = x c := by
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]
    change x (π.symm (π c)) = x c
    rw [π.symm_apply_apply]
  exact ⟨hi ▸ hU i, hj ▸ hU j⟩

theorem mean_planar (β : ℝ) (p : Site →+ T) {i j a b : Fin N} (hij : i ≠ j) (hab : a ≠ b)
    (F : (T → ℝ) → ℝ) :
    mean (action β p) (fun σ : T → Spin N => F fun x => planar a b (σ x)) =
      mean (action β p) fun σ => F fun x => planar i j (σ x) := by
  obtain ⟨U, hU⟩ := exists_rotation hij hab
  rw [← mean_rotated β p U]
  congr 1
  funext σ
  congr 1
  funext x
  simp only [planar, rotateLayer_apply, (hU _).1, (hU _).2]

theorem torusGain_plane (β : ℝ) (p : Site →+ T) {i j a b : Fin N} (hij : i ≠ j) (hab : a ≠ b)
    (t : T × Fin 3 → ℝ) : torusGain β p a b t = torusGain β p i j t := by
  obtain ⟨U, hU⟩ := exists_rotation hij hab
  have ha (σ : T → Spin N) : action β p (rotateLayer (fun _ => U) σ) = action β p σ := by
    unfold action torusEnergy
    simp only [rotateLayer_apply, U.inner_map_map]
  have ht (σ : T → Spin N) : twist Prod.fst (Large.target p) (fun _ => β) a b t
      (rotateLayer (fun _ => U) σ) = twist Prod.fst (Large.target p) (fun _ => β) i j t σ := by
    simp only [twist, contact, wedge, rotateLayer_apply, (hU _).1, (hU _).2]
  unfold torusGain Large.gain Large.ratio
  rw [← (rotateLayer_preserving fun _ : T => U).integral_comp
    (rotateLayer fun _ => U).measurableEmbedding (fun σ =>
      Complex.exp (twist Prod.fst (Large.target p) (fun _ => β) a b t σ) * (Real.exp (action β p σ) : ℂ))]
  simp only [ha, ht]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure
end
