module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Screen
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-!
# A common quadratic bound for the magnetic windows

The report lives in a fixed physical ball and avoids a smaller ball.
At the field mesh each coordinate has a uniformly bounded scalar weight,
so the same spin-form bound applies to all of them.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m A r : ℕ} {X H : Observable}

open StatisticalMechanics.PhaseDiagram

def extent (A : ℕ) (v : ℝ) : ℝ := 2 * A * (64 * v)

theorem region_bounds (hn : Tendsto n atTop atTop) (hv : 0 < v) (A : ℕ) :
    ∀ᶠ k in atTop, ∀ x ∈ regionAt A v (n k),
      v < ‖position (mesh (n k)) x‖ ∧ ‖position (mesh (n k)) x‖ ≤ extent A v := by
  have ht := size_limit hn hv
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    ht.eventually_const_lt (by linarith : v < 64 * v)] with k hk hv' x hx
  obtain ⟨hx', hx''⟩ := Finset.mem_sdiff.mp hx
  have hl := lt_of_not_ge (mt mem_box_norm.mpr hx'')
  have hu := mem_box_norm.mp hx'
  have hp : 0 < (n k : ℝ) := Nat.cast_pos.mpr hk
  rw [show ‖position (mesh (n k)) x‖ = (mesh (n k)).val * ‖x‖ from norm_sample_site _ x,
    mesh_val hk, ← div_eq_inv_mul]
  refine ⟨hv'.trans (div_lt_div_of_pos_right hl hp), (div_le_iff₀ hp).mpr (hu.trans ?_)⟩
  simp only [size, extent, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
      (Nat.cast_nonneg _)) (by norm_num)

theorem region_form (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hn : Tendsto n atTop atTop) (hv : 0 < v) (A : ℕ) (hD : 0 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop, ∀ g : Site → ℝ,
      (∀ x, |g x| ≤ D) →
      spinForm ν (regionAt A v (n k)) (fun x => |scale z (n k) * g x|) ≤ B := by
  obtain ⟨B, hB, hb⟩ := SmallWindow.spinForm_bound hν hS h h.upper
    (by norm_num) (extent A v)
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  refine ⟨D ^ 2 * B, by positivity, ?_⟩
  filter_upwards [region_bounds hn hv A, ha.eventually_le_const zero_lt_one,
    (Ratio.tendsto_atBot_of_vanishing ha).eventually hb] with k hk hu hb' g hg
  have ht := hb' 1 0 (regionAt A v (n k)) (fun x => g x / D) hu le_rfl
    (fun x _ => by rw [abs_div, abs_of_pos hD]; exact (div_le_one hD).mpr (hg x))
    (fun x hx => by
      rw [sub_zero, mul_one]
      exact (norm_sample_site _ _).symm.le.trans (hk x hx).2)
  rw [Real.one_rpow, one_pow, mul_one] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (sq_nonneg D))
  simp only [spinForm, scale, Function.comp_apply, ← mul_div_assoc, abs_div, abs_of_pos hD,
    Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  field_simp

private theorem scalar_signal_le (a b : ℝ) :
    Real.exp (2 * |a + b|) ≤
      (Real.exp (4 * a) + Real.exp (-4 * a)) + (Real.exp (4 * b) + Real.exp (-4 * b)) := by
  have h (x) : Real.exp (4 * |x|) ≤ Real.exp (4 * x) + Real.exp (-4 * x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  rcases le_total |a| |b| with hab | hab
  · exact (Real.exp_le_exp.mpr (show 2 * |a + b| ≤ 4 * |b| by
      linarith only [abs_add_le a b, hab])).trans
      ((h b).trans (le_add_of_nonneg_left (by positivity)))
  exact (Real.exp_le_exp.mpr (show 2 * |a + b| ≤ 4 * |a| by
    linarith only [abs_add_le a b, hab])).trans
    ((h a).trans (le_add_of_nonneg_right (by positivity)))

theorem Outside.two (ho : Outside q r) (hν : IsFreeBoundaryState betaChi ν)
    {Y : Finset Site} (hy : ∀ x ∈ Y, x ∉ box (8*r)) {c : Fin 2 → Site → ℝ}
    (hB : 0 ≤ B) (hb : ∀ i, spinForm ν Y (fun x => |c i x|) ≤ B) :
    (∫ σ, Real.exp (2 * |∑ i, scalar Y (c i) i σ|) ∂q.toMeasure) ≤
      4 * Real.exp (4 ^ 2 * B) := by
  let Q (i : Fin 2) (u : ℝ) : Observable := fun σ => Real.exp (u * scalar Y (c i) i σ)
  have hi (i u) : Integrable (Q i u) q.toMeasure :=
    (IsBoundedObservable.of_continuous
      (continuous_const.mul (scalar_continuous Y (c i) i)).rexp).integrable q
  have bound (i : Fin 2) : (∫ σ, Q i 4 σ + Q i (-4) σ ∂q.toMeasure) ≤
      2 * Real.exp (4 ^ 2 * B) := by
    rw [integral_add (hi i _) (hi i _), two_mul]
    simpa only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)] using!
      add_le_add (ho.pressure hν hy i hB (hb i) 4) (ho.pressure hν hy i hB (hb i) (-4))
  have hf : IsBoundedObservable (fun σ => Real.exp (2 * |∑ i, scalar Y (c i) i σ|)) :=
    .of_continuous (continuous_const.mul
      (continuous_finsetSum _ fun i _ => scalar_continuous Y (c i) i).abs).rexp
  refine (integral_mono (hf.integrable q) (((hi 0 4).add (hi 0 (-4))).add
    ((hi 1 4).add (hi 1 (-4)))) ?_).trans ?_
  · intro σ
    simp only [Pi.add_apply, Fin.sum_univ_two]
    exact scalar_signal_le _ _
  · rw [integral_add' ((hi 0 4).add (hi 0 (-4))) ((hi 1 4).add (hi 1 (-4)))]
    exact (add_le_add (bound 0) (bound 1)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
