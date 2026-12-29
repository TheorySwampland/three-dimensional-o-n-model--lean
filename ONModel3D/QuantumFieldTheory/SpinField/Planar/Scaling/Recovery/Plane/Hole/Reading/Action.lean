module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Sector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Splice

/-! Bounded cylinder readings act on the finite sample vacuum by local
diagonal multiplication and generate physical vectors after compression. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reading

open Filter Matrix MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane (Bit block block_mono layer mem_block)
open NonGaussian (betaChi)
open scoped Matrix.Norms.L2Operator

private theorem diagonal_onRegion {D s : Finset Bit} (h : s ⊆ D)
    (f : UniqueCFT.Entropy.Pattern s → ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := UniqueCFT.Entropy.Pattern D)
      (Matrix.diagonal (f ∘ Light.Wave.restrictBits h)) =
      Light.Wave.onRegion h (Matrix.diagonal f) := by
  unfold Light.Wave.onRegion
  apply congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := UniqueCFT.Entropy.Pattern D))
  ext p q
  by_cases hpq : p = q
  · subst q
    simp [Function.comp_def]
  · by_cases hbit : Light.Wave.restrictBits h p = Light.Wave.restrictBits h q
    · have hrest : Light.Wave.rest s p ≠ Light.Wave.rest s q := fun he =>
        hpq ((Assembly.divide h).injective (Prod.ext he hbit))
      simp [Matrix.diagonal_apply, Matrix.one_apply, hpq, hrest]
    · simp [Matrix.diagonal_apply, hpq, hbit]

variable (a : ℕ → Reading)

def rowMultiplier (p : Light.Index) : Light.Wave.Layer p →L[ℂ] Light.Wave.Layer p :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := UniqueCFT.Entropy.Pattern (Light.Patch.total p))
    (Matrix.diagonal fun x => ((a p.1).wave p x : ℂ))

theorem rowMultiplier_norm (p : Light.Index) : ‖rowMultiplier a p‖ ≤ 1 := by
  rw [rowMultiplier, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (a p.1).abs_wave_le_one p x

def multiplier : Light.Ultra.operators Light.Wave.Layer :=
  ⟨rowMultiplier a, 1, rowMultiplier_norm a⟩

theorem multiplier_norm (p : Light.Index) : ‖(multiplier a).val p‖ ≤ 1 :=
  rowMultiplier_norm a p

theorem norm_operator_multiplier (V : Ultrafilter Light.Index) :
    ‖Light.Ultra.operator V (multiplier a)‖ ≤ 1 :=
  Light.Ultra.norm_operator V zero_le_one (.of_forall (multiplier_norm a))

theorem multiplier_state (V : Ultrafilter Light.Index) :
    Light.Ultra.operator V (multiplier a) (Light.Ultra.vector V Light.Wave.state) =
      Light.Ultra.vector V (waveSeq a) := by
  rw [Light.Ultra.operator_vector]
  apply Light.Ultra.vector_eq
  refine .of_forall fun p => ?_
  rw [Light.Ultra.act_apply]
  change rowMultiplier a p (Light.Wave.state.val p) = (a p.1).waveVector p
  ext x
  change (rowMultiplier a p (Light.Wave.state.val p)).ofLp x = ((a p.1).waveVector p).ofLp x
  rw [rowMultiplier, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, waveVector,
    Project.read_apply, Complex.ofReal_mul]
  rfl

variable (P : ℕ → Finset UniqueCFT.Entropy.Sweep.Site)

private theorem eventually_fits (U : Filter ℕ)
    (hs : ∀ i b, b ∈ (a i).s → b.1 ∈ P i) :
    ∀ᶠ p in Light.mesh U,
      (a p.1).s ⊆ block p.2.2 (P p.1) ∧ P p.1 ⊆ layer p.2.1 := by
  apply Light.eventually_mesh.mpr
  refine .of_forall fun i => ?_
  filter_upwards [Scaling.Equator.Plane.Limit.eventually_layer (P i)] with n hn
  have hk : ∀ᶠ k : ℕ in atTop, ∀ b ∈ (a i).s, b.2 < k :=
    (eventually_all_finset _).mpr fun b _ => eventually_gt_atTop b.2
  filter_upwards [hk] with k hk
  exact ⟨fun b hb => mem_block.mpr ⟨hs i b hb, hk b hb⟩, hn⟩

theorem multiplier_on {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (hs : ∀ i b, b ∈ (a i).s → b.1 ∈ P i) :
    Light.Wave.On V (fun i _ => P i) (multiplier a) := by
  filter_upwards [(eventually_fits a P U hs).filter_mono hv] with p hp
  obtain ⟨hs, hP⟩ := hp
  have h : block p.2.2 (P p.1) ⊆ Light.Patch.total p := block_mono le_rfl hP
  let f (x : UniqueCFT.Entropy.Pattern (block p.2.2 (P p.1))) : ℂ :=
    (a p.1).f (Light.Wave.restrictBits hs x)
  refine ⟨h, Matrix.diagonal f, ?_⟩
  change rowMultiplier a p = Light.Wave.onRegion h (Matrix.diagonal f)
  rw [rowMultiplier, ← diagonal_onRegion h f]
  apply congrArg (fun q : UniqueCFT.Entropy.Pattern (Light.Patch.total p) → ℂ =>
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := UniqueCFT.Entropy.Pattern (Light.Patch.total p))
      (Matrix.diagonal q))
  funext x
  rw [wave, dite_eq_left (hs.trans h)]
  rfl

theorem exists_wave_action {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (hs : ∀ i b, b ∈ (a i).s → b.1 ∈ P i) :
    ∃ X : Light.Ultra.operators Light.Wave.Layer,
      Light.Wave.On V (fun i _ => P i) X ∧
      Light.Ultra.operator V X (Light.Ultra.vector V Light.Wave.state) =
        Light.Ultra.vector V (waveSeq a) :=
  ⟨multiplier a, multiplier_on a P hv hs, multiplier_state a V⟩

theorem waveSeq_project_mem_physical {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hv : (V : Filter Light.Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)
    (hs : ∀ i b, b ∈ (a i).s → b.1 ∈ P i)
    (hP : Light.Plane.Framed V t (fun i _ => P i)) :
    ((Light.Plane.clock hν t).regular V).orthogonalProjectionOnto
      (Light.Ultra.vector V (waveSeq a)) ∈ Light.Plane.physical hν hv ht := by
  obtain ⟨X, hX, hact⟩ := exists_wave_action a P hv hs
  have hp := Light.Plane.compress_physical hν hv ht hP hX
    (Light.Plane.ground_physical hν hv ht)
  rw [Light.Ultra.Flow.compress_apply] at hp
  change ((Light.Plane.clock hν t).regular V).orthogonalProjectionOnto
    (Light.Ultra.operator V X (Light.Ultra.vector V Light.Wave.state)) ∈
    Light.Plane.physical hν hv ht at hp
  rwa [hact] at hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reading
end
