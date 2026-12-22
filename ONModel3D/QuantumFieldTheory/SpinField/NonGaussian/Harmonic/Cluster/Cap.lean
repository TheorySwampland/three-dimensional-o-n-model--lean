module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Block

/-! At a mirror distance of four support radii, the two copies of the entire word remain separated. Apply the row estimate there before taking any continuum limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal shift)
open Half (observable observable_map observable_local observable_cont)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t C D K : ℝ}
  {k l r R : ℕ} {q : Fin k → Label} {b : Fin k → Fin 2}
  {x : Fin k → Site} {y : Fin l → Site} {X : Config 2 k} {Y : Config 2 l}
  {a d : Site}

theorem Fits.distance (hx : Fits a r t x) (hy : Fits d r t y)
    (had : (r:ℝ) + r + t ≤ dist a d) (i : Fin k) (j : Fin l) : t ≤ dist (x i) (y j) := by
  have ha := hx.inside i
  rw [dist_comm] at ha
  linarith only [had,ha,hy.inside j,dist_triangle a (x i) d,dist_triangle (x i) (y j) d]

theorem Fits.append (hx : Fits a r t x) (hy : Fits d r t y)
    (had : (r:ℝ) + r + t ≤ dist a d) : Scale.Gap (Fin.append x y) t := by
  intro p
  refine Fin.addCases (fun i => ?_) (fun i => ?_) p
  · intro s
    refine Fin.addCases (fun j => ?_) (fun j => ?_) s
    · intro h
      rw [Fin.append_left,Fin.append_left]
      exact hx.gap i j (fun he => h (congrArg (Fin.castAdd _) he))
    intro _
    rw [Fin.append_left,Fin.append_right]
    exact hx.distance hy had i j
  intro s
  refine Fin.addCases (fun j => ?_) (fun j => ?_) s
  · intro _
    rw [Fin.append_right,Fin.append_left,dist_comm]
    exact hx.distance hy had j i
  intro h
  rw [Fin.append_right,Fin.append_right]
  exact hy.gap i j (fun he => h (congrArg (Fin.natAdd _) he))

theorem Fits.square (hx : Fits 0 r t x) (ht : t ≤ (r:ℝ)) (n : Normal) :
    Scale.Gap (Fin.append x (n.mirror (4*r:ℕ) ∘ x)) t := by
  refine hx.append (hx.isometry (n.mirror_isometry _)) ?_
  rw [n.dist_mirror,map_zero,Int.cast_zero,sub_zero]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith only [ht,Nat.cast_nonneg (α := ℝ) r]

theorem lattice_bound (hν : IsFreeBoundaryState betaChi ν)
    (hl : ∀ q, kernel ν R q x ≤ scale q (Real.sqrt D) D)
    (q : Fin k → Label) (b : Fin k → Fin 2) :
    |Cartesian.lattice ν R q b x| ≤ scale q (Real.sqrt D) D := by
  rw [Cartesian.lattice_eq hν]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ z, ‖Cartesian.coeff b z‖ * scale q (Real.sqrt D) D := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [abs_mul,abs_of_nonneg (kernel_nonneg hν ..)]
      exact mul_le_mul (Complex.abs_re_le_norm _)
        ((hl _).trans_eq (Cartesian.scale_side q z _ _)) (kernel_nonneg hν ..) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,Cartesian.sum_weights,one_mul]

theorem cap (hν : IsFreeBoundaryState betaChi ν)
    (ht : t ≤ (r:ℝ)) (hu : ∀ (x : Fin (k+k) → Site), Scale.Gap x t →
      ∀ q, kernel ν R q x ≤ scale q (Real.sqrt D) D)
    (q : Fin k → Label) (b : Fin k → Fin 2) :
    Prediction.Cap ν.toMeasure (signals ν R q b r t) (4*r)
      ((norm ν R q)^2 * scale (Fin.append q q) (Real.sqrt D) D) := by
  rintro i _ ⟨x,hx,rfl⟩
  let n := Normal.axis i
  let T := n.mirror (4*r:ℕ)
  let F := observable ν R q b x
  have hs : MemLp F 2 ν.toMeasure :=
    (observable_cont ..).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hp := n.mirror_preserving (Threshold.reflected hν).1 (4*r:ℕ)
  have he : (∫ σ, F (σ ∘ T) ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
    have ha := integral_map hp.aemeasurable (observable_cont ν R q b x).aestronglyMeasurable
    rw [hp.map_eq] at ha
    exact ha.symm
  have hv : (∫ σ, F σ * F (σ ∘ T) ∂ν.toMeasure) =
      Cartesian.lattice ν R (Fin.append q q) (Fin.append b b) (Fin.append x (T ∘ x)) := by
    refine integral_congr_ae (.of_forall fun σ => ?_)
    exact (congrArg (F σ * ·) (observable_map ν R q b x T σ).symm).trans
      (Half.append ν R q b x q b (T ∘ x) σ).symm
  change covariance (fun σ => norm ν R q * F σ)
    (fun σ => norm ν R q * F (σ ∘ T)) ν.toMeasure ≤ _
  have ht' : MemLp (fun σ => F (σ ∘ T)) 2 ν.toMeasure := hs.comp_measurePreserving hp
  rw [covariance_const_mul_left,covariance_const_mul_right,← mul_assoc,← sq,
    covariance_eq_sub hs ht',he]
  simp only [Pi.mul_apply,hv]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_self_nonneg _)).trans
    ((le_abs_self _).trans (lattice_bound hν (hu _ (hx.square ht n)) _ _))) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster
end
