module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Product
import Mathlib.Tactic.Positivity

/-! Recover the inserted column from measurements in a fixed basis. Interpolation
in the displacement uses the same scalar sample at every depth and lag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Module Network Selection.Path WordJet PowerSeries
open scoped Topology

variable {ι X I : Type} [Fintype ι] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (b : Basis I ℝ X) {n : ℕ} {M : ℝ}
    {p q : X → X → ι → Direction}

def extend : (I → ι → ℝ) ≃L[ℝ] Flow.Column X (ι → ℝ) :=
  ((b.constr ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

def sampleColumn (p : X → X → ι → Direction) :
    FormalMultilinearSeries ℝ X (Flow.Column X (ι → ℝ)) :=
  fun k => (extend b).toContinuousLinearMap.compContinuousMultilinearMap
    (ContinuousMultilinearMap.pi fun j => ContinuousMultilinearMap.pi fun a =>
      Arm.represent (fun x => p x (b j) a) k)

theorem on_basis (p : X → X → ι → Direction) (n : ℕ) (u : Fin n → X) (j : I) (a : ι) :
    sampleColumn b p n u (b j) a = Arm.represent (fun x => p x (b j) a) n u := by
  let f := fun h i => Arm.represent (fun x => p x (b h) i) n u
  change b.constr ℝ f (b j) a = f j a
  rw [Basis.constr_basis]

theorem sample_diagonal (h : ∀ j a, Arm.Graded (fun x => p x (b j) a))
    (n : ℕ) (x : X) (L : X →ₗ[ℝ] (ι → ℝ)) (hL : ∀ j a, coeff n (p x (b j) a) = L (b j) a) :
    sampleColumn b p n (fun _ => x) = L.toContinuousLinearMap := by
  apply (extend b).symm.injective
  ext j a
  change sampleColumn b p n (fun _ => x) (b j) a = L (b j) a
  rw [on_basis,(h j a).diagonal,hL]

theorem sample_sub (p q : X → X → ι → Direction) (n : ℕ) :
    sampleColumn b (p-q) n = sampleColumn b p n - sampleColumn b q n := by
  apply ContinuousMultilinearMap.ext
  intro u
  apply (extend b).symm.injective
  ext j a
  change sampleColumn b (p-q) n u (b j) a =
    sampleColumn b p n u (b j) a - sampleColumn b q n u (b j) a
  rw [on_basis,on_basis,on_basis]
  exact congrArg (fun f => f u) (Arm.represent_sub (fun x => p x (b j) a)
    (fun x => q x (b j) a) n)

def cost (ι : Type) [Fintype ι] (n : ℕ) :=
  ‖(extend (ι := ι) b).toContinuousLinearMap‖ * ‖(Arm.sample X n).restore‖

set_option maxHeartbeats 1200000 in
theorem cost_nonneg (ι : Type) [Fintype ι] (n : ℕ) : 0 ≤ cost b ι n :=
  mul_nonneg (norm_nonneg (extend (ι := ι) b).toContinuousLinearMap)
    (norm_nonneg (Arm.sample X n).restore)

set_option maxHeartbeats 700000 in
theorem sample_bound (hM : 0 ≤ M)
    (hp : ∀ j a x, ‖x‖ ≤ 1 → |coeff n (p x (b j) a)| ≤ M) :
    ‖sampleColumn b p n‖ ≤ cost b ι n * M := by
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (cost_nonneg b ι n) hM)
  intro u
  let e := (extend (ι := ι) b).toContinuousLinearMap
  let v : I → ι → ℝ := fun j a => Arm.represent (fun x => p x (b j) a) n u
  have hc := mul_nonneg (norm_nonneg (Arm.sample X n).restore) hM
  have hv : ‖v‖ ≤ ‖(Arm.sample X n).restore‖ * M * ∏ i, ‖u i‖ := by
    have hu := mul_nonneg hc (Finset.prod_nonneg (s := Finset.univ) fun i _ => norm_nonneg (u i))
    refine (pi_norm_le_iff_of_nonneg hu).mpr fun j =>
      (pi_norm_le_iff_of_nonneg hu).mpr fun a => ?_
    exact (Arm.represent (fun x => p x (b j) a) n).le_of_opNorm_le
      (Arm.represent_bound hM (hp j a)) u
  change ‖e v‖ ≤ ‖e‖ * ‖(Arm.sample X n).restore‖ * M * ∏ i, ‖u i‖
  rw [mul_assoc ‖e‖,mul_assoc ‖e‖]
  exact (e.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg e))

variable {σ : Type} {l : Filter σ} {K : σ → X → X → ι → Direction} {L : Flow.Column X (ι → ℝ)}

theorem sample_limit
    (hg : ∀ᶠ s in l, ∀ j a, Arm.Graded (fun x => K s x (b j) a))
    (h : ∀ j a, Tendsto (fun s => coeff 0 (K s 0 (b j) a)) l (𝓝 (L (b j) a))) :
    Tendsto (fun s => origin (sampleColumn b (K s))) l (𝓝 L) := by
  have he : Tendsto (fun s => (extend b).symm (origin (sampleColumn b (K s)))) l
      (𝓝 ((extend b).symm L)) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun a => (h j a).congr' ?_
    filter_upwards [hg] with s hs
    change _ = sampleColumn b (K s) 0 (fun _ => 0) (b j) a
    rw [on_basis,(hs j a).diagonal]
  simpa only [Function.comp_def,ContinuousLinearEquiv.apply_symm_apply] using
    ((extend b).continuous.tendsto _).comp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
