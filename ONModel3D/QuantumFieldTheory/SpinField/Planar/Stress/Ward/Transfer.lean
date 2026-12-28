module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.MagneticLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Multiplet

/-! Pass the leading three-spin fusion through point splitting. The error
is uniform in the collision scale because the magnetic majorant contains
no power of the distance to the stress center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian Insertion.Wick Stress.Geometry
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {u : Point 2}
  {y : Config 2 n} {A : Tensor}

private theorem limit_approx {F : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
      |F s - H h s| < ε)
    (hb : ∀ᶠ h in 𝓝[>] (0:ℝ), Tendsto (H h) (𝓝[>] 0) (𝓝 0)) :
    Tendsto F (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨h, he, ht⟩ := ((ha _ (half_pos hε)).and hb).exists
  filter_upwards [he, Metric.tendsto_nhds.mp ht _ (half_pos hε)] with s hs hs'
  rw [← Real.dist_eq] at hs
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hs hs').trans_eq (add_halves ε))

theorem pair_approx (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (hA : A.IsSymm) (hu : u ≠ 0) (i : Fin 2) (l : Fin n → Fin 2)
    (hy : Function.Injective (Fin.cons 0 y)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
      |headValue G A i l y u s - pairValue G Δ B A i l y u t s| < ε := by
  let R := 2 / radius u
  have hru := radius_pos hu
  have hR : 0 < R := by unfold R; positivity
  have h₁ : 2 ≤ R * radius u := (div_mul_cancel₀ _ hru.ne').ge
  obtain ⟨e, he⟩ := exists_last (0 : Fin (n+1))
  let D := magneticCount Δ (n+1) * magneticWeight Δ e (Fin.cons 0 y)
  have hl : Tendsto (fun t => profileError G Δ B A (R*t) * R^3 * D)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (((profileError_tendsto hp hA).comp (Insertion.Radial.tendsto_width hR)).mul_const
        (R^3)).mul_const D
  filter_upwards [self_mem_nhdsWithin, Insertion.Radial.narrow_width hR,
    hl.eventually_lt_const hε] with t ht ht' h₀
  filter_upwards [self_mem_nhdsWithin, centered_separation hy hR h₁] with s hs hs'
  change 0 < s at hs
  change 0 < t at ht
  have heq : R / s * (s * t) = R*t := by rw [← mul_assoc, div_mul_cancel₀ _ hs.ne']
  have hb := magnetic_error hν hS h hG hg hp hs'.1 (mul_pos hs ht)
    (heq.trans_lt ht') (Fin.cons i l) hs'.2.1 he hy hs'.2.2 hA
  rw [heq] at hb
  rw [headValue, pairValue, abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos (pow_pos hs 3)]
  refine ((mul_le_mul_of_nonneg_left hb (pow_nonneg hs.le 3)).trans_eq ?_).trans_lt h₀
  unfold D
  field_simp

/-- The normalized stress with one nearby magnetic leg is proportional,
to leading order, to the one with a fixed same-color spectator. -/
theorem head_transfer (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (hf : Fusion.Magnetic K Δ) (hA : A.IsSymm) (hu : u ≠ 0)
    (i : Fin 2) (l : Fin n → Fin 2) (hy : Function.Injective (Fin.cons 0 y)) :
    Tendsto (fun s => headValue G A i l y u s -
      K (n+1) (Fin.cons i l) (Fin.cons 0 y) *
        headValue G A i ![i] ![StressTensor.Charge.e] u s) (𝓝[>] 0) (𝓝 0) := by
  let c := K (n+1) (Fin.cons i l) (Fin.cons 0 y)
  have h₀ : Function.Injective (Fin.cons (0 : Point 2) ![StressTensor.Charge.e]) :=
    Pole.injective
  let H := fun t s => pairValue G Δ B A i l y u t s -
    c * pairValue G Δ B A i ![i] ![StressTensor.Charge.e] u t s
  refine limit_approx (H := H) ?_ ?_
  · intro ε hε
    let δ := ε / (1 + |c|)
    have hδ : 0 < δ := by unfold δ; positivity
    have hsum : δ + |c| * δ = ε := by
      calc
        _ = (1 + |c|) * δ := by ring
        _ = ε := mul_div_cancel₀ _ (by positivity)
    filter_upwards [pair_approx hν hS h hG hg hp hA hu i l hy δ hδ,
      pair_approx hν hS h hG hg hp hA hu i ![i] h₀ δ hδ] with t ha hb
    filter_upwards [ha, hb] with s ha' hb'
    change |headValue G A i l y u s - c * headValue G A i ![i] ![StressTensor.Charge.e] u s -
      H t s| < ε
    unfold H
    rw [sub_sub_sub_comm, ← mul_sub]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul]
    exact (add_lt_add_of_lt_of_le ha' (mul_le_mul_of_nonneg_left hb'.le
      (abs_nonneg c))).trans_eq hsum
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (radius_pos hu)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    obtain ⟨p, h₁⟩ := pair_limit hf hG i A B ht ht'
    have h₂ := (h₁ n l y hy).sub ((h₁ 1 ![i] _ h₀).const_mul c)
    have hn : K 2 (Fin.cons i ![i]) (Fin.cons (0 : Point 2) ![StressTensor.Charge.e]) = 1 :=
      (Pole.magnetic h.normalization i i).trans (ite_eq_left rfl)
    change Tendsto (H t) (𝓝[>] 0) (𝓝 (p * c - c * (p * K 2 (Fin.cons i ![i])
      (Fin.cons (0 : Point 2) ![StressTensor.Charge.e])))) at h₂
    rw [hn, mul_one, mul_comm p c, sub_self] at h₂
    exact h₂

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
