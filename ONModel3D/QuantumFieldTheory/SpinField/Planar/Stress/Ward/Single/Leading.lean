module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Leading

/-! The leading angular coefficient is fixed by the three-magnetic-leg
fusion identity, first at the marked origin, then at any marked slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Stress.Geometry
open Critical.Interaction hiding radius
open Shear.Single (ordered ordered_spin splitting)
open Scaling NonGaussian Insertion.Wick QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {n j k : ℕ} {u x : Point 2} {y : Config 2 n} {A : Tensor}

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

theorem marked_approx (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (B : ℝ)
    (hA : A.IsSymm) (hu : u ≠ 0) (i : Fin 2) (l : Fin n → Fin 2)
    (hy : Function.Injective (Fin.cons 0 y)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
      |headValue (ordered K Δ B) A i l y u s - pairValue (ordered K Δ B) Δ B A i l y u t s| < ε := by
  let R := 2 / radius u
  have hru := radius_pos hu
  have hR : 0 < R := by unfold R; positivity
  have h₁ : 2 ≤ R * radius u := (div_mul_cancel₀ _ hru.ne').ge
  obtain ⟨e, he⟩ := exists_last (0 : Fin (n+1))
  let D := magneticCount Δ (n+1) * magneticWeight Δ e (Fin.cons 0 y)
  have hl : Tendsto (fun t => profileError (ordered K Δ B) Δ B A (R*t) * R^3 * D)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (((profileError_tendsto (splitting hν hS h B) hA).comp (Insertion.Radial.tendsto_width hR)).mul_const
        (R^3)).mul_const D
  filter_upwards [self_mem_nhdsWithin, Insertion.Radial.narrow_width hR,
    hl.eventually_lt_const hε] with t ht ht' h₀
  filter_upwards [self_mem_nhdsWithin, centered_separation hy hR h₁] with s hs hs'
  change 0 < s at hs
  change 0 < t at ht
  have heq : R / s * (s * t) = R*t := by rw [← mul_assoc, div_mul_cancel₀ _ hs.ne']
  have hb := ordered_error hν hS h B hs'.1 (mul_pos hs ht)
    (heq.trans_lt ht') (Fin.cons i l) hs'.2.1 he hy hs'.2.2 hA
  rw [heq] at hb
  rw [headValue, pairValue, abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos (pow_pos hs 3)]
  refine ((mul_le_mul_of_nonneg_left hb (pow_nonneg hs.le 3)).trans_eq ?_).trans_lt h₀
  unfold D
  field_simp

/-- The normalized stress with one nearby magnetic leg is proportional,
to leading order, to the one with a fixed same-color spectator. -/
theorem marked_transfer (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (B : ℝ)
    (hf : Fusion.Magnetic K Δ) (hA : A.IsSymm) (hu : u ≠ 0)
    (i : Fin 2) (l : Fin n → Fin 2) (hy : Function.Injective (Fin.cons 0 y)) :
    Tendsto (fun s => headValue (ordered K Δ B) A i l y u s -
      K (n+1) (Fin.cons i l) (Fin.cons 0 y) *
        headValue (ordered K Δ B) A i ![i] ![StressTensor.Charge.e] u s) (𝓝[>] 0) (𝓝 0) := by
  let c := K (n+1) (Fin.cons i l) (Fin.cons 0 y)
  have h₀ : Function.Injective (Fin.cons (0 : Point 2) ![StressTensor.Charge.e]) :=
    Pole.injective
  let H := fun t s => pairValue (ordered K Δ B) Δ B A i l y u t s -
    c * pairValue (ordered K Δ B) Δ B A i ![i] ![StressTensor.Charge.e] u t s
  refine limit_approx (H := H) ?_ ?_
  · intro ε hε
    let δ := ε / (1 + |c|)
    have hδ : 0 < δ := by unfold δ; positivity
    have hsum : δ + |c| * δ = ε := by
      calc
        _ = (1 + |c|) * δ := by ring
        _ = ε := mul_div_cancel₀ _ (by positivity)
    filter_upwards [marked_approx hν hS h B hA hu i l hy δ hδ,
      marked_approx hν hS h B hA hu i ![i] h₀ δ hδ] with t ha hb
    filter_upwards [ha, hb] with s ha' hb'
    change |headValue (ordered K Δ B) A i l y u s - c * headValue (ordered K Δ B) A i ![i] ![StressTensor.Charge.e] u s -
      H t s| < ε
    unfold H
    rw [sub_sub_sub_comm, ← mul_sub]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul]
    exact (add_lt_add_of_lt_of_le ha' (mul_le_mul_of_nonneg_left hb'.le
      (abs_nonneg c))).trans_eq hsum
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (radius_pos hu)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    obtain ⟨p, h₁⟩ := pair_limit hf (ordered_magnetic K Δ B) i A B ht ht'
    have h₂ := (h₁ n l y hy).sub ((h₁ 1 ![i] _ h₀).const_mul c)
    have hn : K 2 (Fin.cons i ![i]) (Fin.cons (0 : Point 2) ![StressTensor.Charge.e]) = 1 :=
      (Pole.magnetic h.normalization i i).trans (ite_eq_left rfl)
    change Tendsto (H t) (𝓝[>] 0) (𝓝 (p * c - c * (p * K 2 (Fin.cons i ![i])
      (Fin.cons (0 : Point 2) ![StressTensor.Charge.e])))) at h₂
    rw [hn, mul_one, mul_comm p c, sub_self] at h₂
    exact h₂

theorem ordered_swap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (l : Fin n → Fin 2) (hx : Function.Injective (Fin.cons x y))
    (A : Tensor) (a b : Fin n) :
    singleStress (ordered K Δ B) A (l ∘ Equiv.swap a b) (y ∘ Equiv.swap a b) x =
      singleStress (ordered K Δ B) A l y x := by
  have hi := hx.comp (Equiv.swap a.succ b.succ).injective
  rw [swap_cons] at hi
  have ht (k : Fin n) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < radius (y k - x) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (radius_pos (sub_ne_zero.mpr
      (fun he => (Fin.cons_injective_iff.mp hx).1 ⟨k,he⟩))))
  unfold singleStress
  rw [model_pair, model_pair]
  refine tendsto_nhds_unique (Shear.single_of_scaling hν hS h _ B _
    (p := (x, y ∘ Equiv.swap a b)) hi) ((Shear.single_of_scaling hν hS h _ B l
      (p := (x,y)) hx).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, eventually_all.mpr ht] with t ht' ht''
  exact (Insertion.Contact.split_permute (magneticExtension_conformal hν hS h)
    (Fin.cons_injective_iff.mp hx).2 ht' ht'' l _ (Equiv.swap a b)).symm

theorem ordered_shift (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (l : Fin n → Fin 2) (hx : Function.Injective (Fin.cons x y))
    (A : Tensor) (v : Point 2) :
    singleStress (ordered K Δ B) A l (fun j => y j + v) (x+v) =
      singleStress (ordered K Δ B) A l y x := by
  simp only [singleStress, model_pair, value]
  simpa only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mulVec, one_smul,
    Real.one_rpow, one_mul] using Shear.single_similar hν hS h B
      (Splitting.symmetricPart_symm A) l hx 1 v 1 (by simp) one_pos

theorem recenter_ordered (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    {y : Config 2 (n+1)} (l : Fin (n+1) → Fin 2) (i : Fin (n+1))
    (hx : Function.Injective (Fin.cons (y i + x) y)) (A : Tensor) :
    singleStress (ordered K Δ B) A l y (y i + x) =
      singleStress (ordered K Δ B) A (Fin.cons (l i) (remove i l)) (Fin.cons 0 (recenter i y)) x := by
  have hxy : Function.Injective (Fin.cons (y i + x + -y i) (fun a => y a + -y i)) := by
    have he : Fin.cons (y i + x + -y i) (fun a => y a + -y i) =
        (fun a => (Fin.cons (y i + x) y : Config 2 (n+2)) a + -y i) :=
      (Fin.comp_cons (fun z => z + -y i) (y i+x) y).symm
    rw [he]
    exact fun _ _ h => hx (add_right_cancel h)
  rw [← ordered_shift hν hS h B l hx A (-y i),
    ← ordered_swap hν hS h B l hxy A 0 i, permute_mark, recenter_eq, add_comm (y i) x,
    add_assoc, add_neg_cancel, add_zero]

theorem ordered_leading (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    Leading (ordered K Δ B) K Δ := by
  have hc := magneticExtension_conformal hν hS h
  have ht := ordered_threePoint hν hS h hB hl
  have hf := Fusion.magnetic_of_conformal hν hS h
  intro m l w hw i v hv D hD
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have he := marked_transfer hν hS h B hf hD hv (l i) (remove i l)
      (recenter_distinct hw i)
    erw [recenter_magnetic hc (fun m l x _ => congrFun (magneticExtension_spin K m l) x)
      hw l i] at he
    have hlim := he.add ((reference_limit ht D (l i) hv).const_mul (K (m+1) l w))
    simp only [sub_add_cancel, zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [stress_eventually hw i hv] with s hs
    exact congrArg (s^3 * ·) (recenter_ordered hν hS h B l i hs D).symm

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
