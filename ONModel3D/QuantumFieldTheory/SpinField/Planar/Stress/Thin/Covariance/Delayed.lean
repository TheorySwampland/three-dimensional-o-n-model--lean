module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Isotropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Quarter

/-! # Delayed mirror spectra for the scalar pin field

Regularity on the punctured space and proper rotation invariance use
the moment mirrors of the limit and the inverse distance bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (planeRotation planeRotation_orthogonal)

variable {N : ℕ+} {μ : FieldLaw N} {b : SpinSpace N} {C : Point 2 → ℝ} {B : ℝ}

theorem delayed (h : Represents μ b C) (hmoment : Wick.MomentData μ)
    (hs : Stationary (fieldPair μ b)) (hC : LocallyIntegrable C volume)
    (hB : 0 ≤ B) (hb : ∀ᵐ x ∂volume, ‖C x‖ ≤ B / ‖x‖)
    (r : ℕ → ℝ) (hp : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0)) :
    DelayedSpectra (fun n => smoothed (fieldPair μ b) (r n) (hp n)) (2 * B) := by
  intro i d hd
  have h₈ : Tendsto (fun n => 8 * r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul 8
  filter_upwards [h₈.eventually (ge_mem_nhds hd)] with n hn
  have hc := (isUnitBumpAt_cubicBump (r n) (hp n)).hasCompactSupport
  obtain ⟨σ,hσ,hm,hp'⟩ := exists_cone_spectrum (continuous_smear h hC _ hc)
    (bounded_smear hs hmoment.integrable _) i d
    (smoothed_axis_hankel hs i (reflection hmoment b (.axis i)) (hp n) hn)
    (fun j hij => smoothed_plus_hankel hs i j hij
      (reflection hmoment b (.diagonal i j hij)) (hp n) hn)
    (fun j hij => smoothed_minus_hankel hs i j hij
      (positive_diagonal hmoment b i j hij) (hp n) hn)
  refine ⟨σ,hσ,hm.le.trans ?_,hp'⟩
  have he : ‖d • Rotation.axis i‖ = d := by simp [Rotation.axis,norm_smul,Pi.norm_single,Real.norm_of_nonneg hd.le]
  have hle := h.smoothed_bound hB hb (hp n) (show 4 * r n ≤ ‖d • Rotation.axis i‖ by
    rw [he]
    linarith)
  rw [he] at hle
  exact (Real.le_norm_self _).trans hle

def bumpScale (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem bumpScale_pos (n) : 0 < bumpScale n := by unfold bumpScale; positivity

theorem bumpScale_limit : Tendsto bumpScale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The continuous representative is obtained as a limit of smoothed
pair readings, simultaneously at every nonzero displacement. -/
structure Regular (μ : FieldLaw N) (b : SpinSpace N) (G : Point 2 → ℝ) : Prop where
  represents : Represents μ b G
  continuous : ∀ z, z ≠ 0 → ContinuousAt G z
  limit : ∀ z, z ≠ 0 →
    Tendsto (fun n => smoothed (fieldPair μ b) (bumpScale n) (bumpScale_pos n) z) atTop (𝓝 (G z))
  even : ∀ z, G (-z) = G z
  invariant : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose * Q = 1 → Q.det = 1 →
    ∀ z, G (Q.mulVec z) = G z

theorem regular (h : Represents μ b C) (hm : Wick.MomentData μ)
    (hC : LocallyIntegrable C volume) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂volume, ‖C x‖ ≤ B / ‖x‖) :
    ∃ G : Point 2 → ℝ, C =ᵐ[volume] G ∧ Regular μ b G := by
  have hd := delayed h hm (stationary hm b) hC hB hb bumpScale bumpScale_pos bumpScale_limit
  have hu := hd.equicontinuous (by positivity) (fun n => even hm b _ (bumpScale_pos n))
  obtain ⟨G,hG,hcont,hlim⟩ := exists_continuous_version
    (h.smoothed_limit hC bumpScale bumpScale_pos bumpScale_limit) hu
  refine ⟨G,hG,h.congr_ae hG,hcont,hlim,?_,(hd.packetLimit (by positivity) hlim).angularCharts.rotation ?_⟩
  · intro z
    by_cases hz : z = 0
    · simp [hz]
    exact tendsto_nhds_unique_of_eventuallyEq (hlim _ (neg_ne_zero.mpr hz)) (hlim _ hz)
      (Eventually.of_forall fun n => even hm b _ (bumpScale_pos n) z)
  intro i j hij x
  by_cases hx : x = 0
  · simp [hx]
  let Q := planeRotation i j (Real.pi / 2)
  have hne : Q.mulVec x ≠ 0 := by
    intro hzero
    have hQ : Q.transpose * Q = 1 := planeRotation_orthogonal hij _
    have hz := congrArg Q.transpose.mulVec hzero
    rw [Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec,Matrix.mulVec_zero] at hz
    exact hx hz
  exact tendsto_nhds_unique_of_eventuallyEq (hlim _ hne) (hlim _ hx)
    (Eventually.of_forall fun n => quarter hm b _ (bumpScale_pos n) i j hij x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
