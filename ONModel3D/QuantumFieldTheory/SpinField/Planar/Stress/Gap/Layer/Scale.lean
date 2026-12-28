module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-!
# Physical size of a chain of lattice walls

Fix the outer scale first. For each length the inner scale is a
positive fixed fraction of it. All floor errors then disappear in
the mesh limit at that length.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Layer

open StatisticalMechanics Construction.Visible Construction.WallGate
open QFTInfra.Lattice.MaximalCorrelation (translate)
open Construction.Displacement.Report (wall)

variable {x : Site} {r s N k : ℕ} {X Y : Observable} {C D : ℝ}

def stepRadius (u : ℝ) (N : ℕ) := u * (1 / 256 : ℝ) ^ N

theorem step_pos (hu : 0 < u) (N : ℕ) : 0 < stepRadius u N := by
  unfold stepRadius
  positivity

theorem step_le (hu : 0 < u) (N : ℕ) : stepRadius u N ≤ u :=
  mul_le_of_le_one_right hu.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem step_growth (hu : 0 < u) (N : ℕ) (p : ℝ) :
    stepRadius u N ^ (-p) = u ^ (-p) * ((256 : ℝ) ^ p) ^ N := by
  have hb : (0 : ℝ) ≤ 1 / 256 := by norm_num
  have he : ((1 / 256 : ℝ) ^ N) ^ (-p) = ((1 / 256 : ℝ) ^ (-p)) ^ N := by
    rw [← Real.rpow_natCast_mul hb, ← Real.rpow_mul_natCast hb, mul_comm]
  rw [stepRadius, Real.mul_rpow hu.le (pow_nonneg hb _), he, one_div,
    Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 256), inv_inv]

theorem step_limit (hn : Tendsto n atTop atTop) (hu : 0 < u) (N : ℕ) :
    Tendsto (fun j => (mesh (n j)).val *
      (Wall.s ⌊stepRadius u N * n j⌋₊ N : ℝ)) atTop (𝓝 u) := by
  have h := (PointSource.fraction_limit hn (step_pos hu N)).const_mul ((256 : ℝ) ^ N)
  have hu' : (256 : ℝ)^N * stepRadius u N = u := by
    rw [stepRadius, mul_left_comm, ← mul_pow, show (256 : ℝ) * (1 / 256) = 1 by norm_num,
      one_pow, mul_one]
  rw [hu'] at h
  refine h.congr fun j => ?_
  rw [Wall.s, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_left_comm]

theorem step_separated {x : ℕ → Site} {y : Point 2} (hn : Tendsto n atTop atTop)
    (hx : Tendsto (fun j => position (mesh (n j)) (x j)) atTop (𝓝 y))
    (hu : 0 < u) (hs : 106 * u < ‖y‖) (N : ℕ) :
    ∀ᶠ j in atTop, 96 * (Wall.s ⌊stepRadius u N * n j⌋₊ N : ℝ) +
      10 * (⌊u * n j⌋₊ : ℝ) < ‖x j‖ := by
  have h := ((step_limit hn hu N).const_mul 96).add ((PointSource.fraction_limit hn hu).const_mul 10)
  filter_upwards [h.eventually_lt hx.norm (by linarith)] with j hj
  apply (mul_lt_mul_iff_right₀ (mesh (n j)).property).mp
  rw [mul_add, mul_left_comm _ 96, mul_left_comm _ 10, ← norm_sample_site]
  exact hj

theorem inside (V : PointSource n) (hn : Tendsto n atTop atTop) (hu : 0 < u) :
    ∀ᶠ j in atTop, V.r j < ⌊u * n j⌋₊ := by
  filter_upwards [(V.support_vanishes hn).eventually_lt
    (PointSource.fraction_limit hn hu) hu] with j hj
  exact Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ (mesh (n j)).property).mp hj)

theorem doubled {U : Fin k → PointSource n} {A : Fin k → ℝ}
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop) (hu : 0 < u)
    (hb : ∀ v : ℝ, 0 < v → v ≤ u → ∀ i, ∀ᶠ j in atTop,
      prediction ((U i).X j) ⌊v * n j⌋₊ ≤ A i * v ^ (-p)) :
    ∃ E : ℝ, 0 < E ∧ ∀ N : ℕ, ∀ᶠ j in atTop, ∀ i,
      prediction ((U i).X j) (2*⌊stepRadius u N * n j⌋₊) ≤
        (E * (A i * u ^ (-p))) * ((256 : ℝ) ^ p) ^ N := by
  obtain ⟨E, hE, he⟩ := predictionComparison ht
  refine ⟨E, hE, fun N => ?_⟩
  have hv := step_pos hu N
  refine eventually_all.mpr fun i => ?_
  filter_upwards [(fraction_grows hn hv).eventually he, (U i).support_fraction hv,
    hb _ hv (step_le hu N) i] with j hj hs hb'
  have hc := hj _ ((U i).bounded j) (dependsOn_box_mono hs ((U i).support j))
    _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  refine hc.trans ((mul_le_mul_of_nonneg_left hb' hE.le).trans_eq ?_)
  rw [step_growth hu, mul_assoc, mul_assoc]

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
