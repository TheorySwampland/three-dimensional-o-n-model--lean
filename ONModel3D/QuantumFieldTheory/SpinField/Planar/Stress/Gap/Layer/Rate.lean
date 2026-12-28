module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Determinant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Scale

/-!
# Rank of point-source pairings at a fixed separation

The inner endpoint has degree p. The outer endpoint requires just
a fixed prediction bound. At every chain length the radii are positive
before passing to the mesh limit, so the prefactor is independent of
that length.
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

variable {U V : Fin k → PointSource n} {y : Point 2} {ξ : ℕ → Site}
    {P : Matrix (Fin k) (Fin k) ℝ} {q : Fin k → ℝ}

private theorem factor (C t : ℝ) (A B : Fin k → ℝ) (N : ℕ) :
    C ^ k * (∏ i, A i * t ^ N) * (∏ j, B j) * (C ^ k / Real.sqrt k.factorial) ^ N =
      (C ^ k * (∏ i, A i) * (∏ j, B j)) *
        ((C * t) ^ k / Real.sqrt k.factorial) ^ N := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, Nat.mul_comm N k, pow_mul, mul_pow C t, mul_div_right_comm, mul_pow]
  ring

theorem rate (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hC : 0 < C) (he : Wall.ContinuousEstimate C)
    (hn : Tendsto n atTop atTop) (hy : y ≠ 0)
    (hx : Tendsto (fun j => position (mesh (n j)) (ξ j)) atTop (𝓝 y))
    (hU : ∀ i, (U i).Degree p) (hV : ∀ j, (V j).Degree (q j))
    (hP : ∀ i j, Tendsto (fun r => mixed ν ((U i).X r) ((V j).X r) 0 (ξ r))
      atTop (𝓝 (P i j))) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ,
      |P.det| ≤ A * (((C * (256 : ℝ) ^ p) ^ k) / Real.sqrt k.factorial) ^ N := by
  choose A hA ha using hU
  obtain ⟨r, hr, hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_all.mpr ha)
  obtain ⟨u, hu, hu'⟩ := exists_between
    (lt_min hr (div_pos (norm_pos_iff.mpr hy) (by norm_num : (0 : ℝ) < 106)))
  have hs : 106 * u < ‖y‖ := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 106)).mp (lt_min_iff.mp hu').2
  obtain ⟨E, hE, hb⟩ := doubled (U := U) (A := A) (p := p) ht hn hu
    (fun _ hv hv' => hh ⟨hv, hv'.trans_lt (lt_min_iff.mp hu').1⟩)
  choose B hB hg using fun j => (hV j).bounded_at_radius hn ht hu (PointSource.fraction_limit hn hu)
  obtain ⟨D, hD, hc⟩ := cost_inner ht
  let F i := E * (A i * u ^ (-p))
  let G j := D * B j
  have hf i : 0 < F i := mul_pos hE (mul_pos (hA i) (Real.rpow_pos_of_pos hu _))
  have hg' j : 0 < G j := mul_pos hD (hB j)
  refine ⟨C ^ k * (∏ i, F i) * (∏ j, G j),
    mul_pos (mul_pos (pow_pos hC _) (Finset.prod_pos fun _ _ => hf _))
      (Finset.prod_pos fun _ _ => hg' _), fun N => ?_⟩
  have hdet := Wall.Approximation.tendsto_det
    (A := fun m => Matrix.of fun i j => mixed ν ((U i).X m) ((V j).X m) 0 (ξ m))
    (B := P) hP
  rw [← factor C ((256 : ℝ) ^ p) F G N]
  refine le_of_tendsto hdet.abs ?_
  have hv := step_pos hu N
  filter_upwards [step_separated hn hx hu hs N, (fraction_grows hn hu).eventually_ge_atTop 2,
    (fraction_grows hn hv).eventually_gt_atTop 0, hb N, eventually_all.mpr hg,
    eventually_all.mpr (fun i => inside (U i) hn hv),
    eventually_all.mpr (fun j => inside (V j) hn hu)] with m h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine (determinant hν hC he hD (hc _ h₂) h₃ (by omega) h₁
    (fun i => (U i).bounded m) (fun j => (V j).bounded m)
    (fun i => dependsOn_box_mono (by have := h₆ i; omega) ((U i).support m))
    (fun j => dependsOn_box_mono (by have := h₇ j; omega) ((V j).support m))).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC.le _)) ?_ ?_ ?_
  · exact Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg ..) (fun i _ => h₄ i)
  · exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hD.le (prediction_nonneg ..))
      (fun j _ => mul_le_mul_of_nonneg_left (h₅ j) hD.le)
  · exact Finset.prod_nonneg fun _ _ => mul_nonneg hD.le (prediction_nonneg ..)
  · exact mul_nonneg (pow_nonneg hC.le _) (Finset.prod_nonneg
      fun i _ => mul_nonneg (hf i).le (by positivity))

theorem count (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hC : 0 < C) (he : Wall.ContinuousEstimate C)
    (hn : Tendsto n atTop atTop) (hy : y ≠ 0)
    (hx : Tendsto (fun j => position (mesh (n j)) (ξ j)) atTop (𝓝 y))
    (hU : ∀ i, (U i).Degree p) (hV : ∀ j, (V j).Degree (q j))
    (hP : ∀ i j, Tendsto (fun r => mixed ν ((U i).X r) ((V j).X r) 0 (ξ r))
      atTop (𝓝 (P i j))) (hpos : P.det ≠ 0) :
    (k : ℝ) ≤ Real.exp 1 * (C * (256 : ℝ) ^ p) ^ 2 := by
  obtain ⟨A, hA, ha⟩ := rate hν ht hC he hn hy hx hU hV hP
  have h := Volume.compare_bases (b := ((C * (256 : ℝ) ^ p) ^ k) / Real.sqrt k.factorial)
    zero_lt_one (abs_pos.mpr hpos) hA
    (fun N => by simpa only [one_pow, mul_one] using ha N)
  simpa only [one_pow, div_one] using Volume.count_bound zero_lt_one
    (show 0 < C * (256 : ℝ) ^ p by positivity) (k := k) (by simpa only [one_pow] using h)

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
