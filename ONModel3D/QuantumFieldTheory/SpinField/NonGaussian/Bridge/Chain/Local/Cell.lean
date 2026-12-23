module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Tent

/-! Bounds for the mass of two marks in overlapping windows. The mass of all pairs of separated cells passes to the full mass by Fatou, and on the lattice it is at most the full sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Harmonic.Spatial (point)
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {r : ℝ} {π φ : Point 2 → ℝ} {j L : ℕ} {X Y : Point 2} {H : Point 2 → Point 2 → ℝ}

/-- The pairs of cells which are not close. -/
def pairs (L j : ℕ) : Finset (Site × Site) := (box (L*2^j) ×ˢ box (L*2^j)).filter fun p => ¬Close p.1 p.2

theorem all_pairs (hπ : Spread r π) (hφ : Spread r φ) (hr : r ≤ L) :
    ∑ p ∈ box (L*2^j) ×ˢ box (L*2^j), cut j π p.1 X*cut j φ p.2 Y = π X*φ Y := by
  rw [Finset.sum_product,← cut_sum hπ hr j X,← cut_sum hφ hr j Y,Finset.sum_mul_sum]

theorem pairs_le (hπ : Spread r π) (hφ : Spread r φ) (hr : r ≤ L) (T : Finset (Site × Site)) (hT : T ⊆ box (L*2^j) ×ˢ box (L*2^j)) :
    ∑ p ∈ T, cut j π p.1 X*cut j φ p.2 Y ≤ π X*φ Y := by
  rw [← all_pairs (j := j) hπ hφ hr]
  exact Finset.sum_le_sum_of_subset_of_nonneg hT fun p _ _ =>
    mul_nonneg ((cut_spread hπ j p.1).nonneg X) ((cut_spread hφ j p.2).nonneg Y)

theorem pairs_eq (hπ : Spread r π) (hφ : Spread r φ) (hr : r ≤ L) (h : 5/2^j < dist X Y) :
    ∑ p ∈ pairs L j, cut j π p.1 X*cut j φ p.2 Y = π X*φ Y := by
  rw [← all_pairs (j := j) hπ hφ hr]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => ?_
  have hc : Close p.1 p.2 := by
    by_contra hc
    exact hn (Finset.mem_filter.mpr ⟨hp,hc⟩)
  by_contra hne
  have h₁ := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have h₂ := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
  refine absurd h (not_lt.mpr ?_)
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  have h₃ := tent_support h₁ k
  have h₄ := tent_support h₂ k
  have h₅ : |(p.1 k:ℝ)-p.2 k| ≤ 3 := by exact_mod_cast hc k
  rw [Pi.sub_apply,Real.norm_eq_abs,le_div_iff₀ (by positivity),mul_comm,← abs_of_pos (by positivity : (0:ℝ) < 2^j),← abs_mul]
  have e : (2:ℝ)^j*(X k-Y k) = ((2:ℝ)^j*X k-p.1 k)+(((p.1 k:ℝ)-p.2 k)-((2:ℝ)^j*Y k-p.2 k)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := abs_sub ((p.1 k:ℝ)-p.2 k) ((2:ℝ)^j*Y k-p.2 k)
  linarith only [this,h₃,h₄,h₅]

/-- Bounds for all pairs of separated cells give a bound for the full mass. -/
theorem cells_fatou (hπ : Spread r π) (hφ : Spread r φ) (hr : r ≤ L) (hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2)
    {C : ℝ≥0∞} (h : ∀ j, ∑ p ∈ pairs L j, double (cut j π p.1) (cut j φ p.2) H ≤ C) : double π φ H ≤ C := by
  let f : ℕ → Point 2 × Point 2 → ℝ≥0∞ := fun j q => ∑ p ∈ pairs L j,
    ENNReal.ofReal (cut j π p.1 q.1)*(ENNReal.ofReal (cut j φ p.2 q.2)*ENNReal.ofReal (H q.1 q.2))
  have hm (j : ℕ) (p : Site × Site) : Measurable fun q : Point 2 × Point 2 =>
      ENNReal.ofReal (cut j π p.1 q.1)*(ENNReal.ofReal (cut j φ p.2 q.2)*ENNReal.ofReal (H q.1 q.2)) :=
    ((cut_spread hπ j p.1).continuous.measurable.comp measurable_fst).ennreal_ofReal.mul
      (((cut_spread hφ j p.2).continuous.measurable.comp measurable_snd).ennreal_ofReal.mul hH.ennreal_ofReal)
  have hf (j : ℕ) : Measurable (f j) := Finset.measurable_sum _ fun p _ => hm j p
  have hi (j : ℕ) : ∫⁻ q, f j q ∂volume.prod volume ≤ C := by
    rw [lintegral_finsetSum _ fun p _ => hm j p]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) (h j)
    exact (double_product (cut_spread hπ j p.1).continuous (cut_spread hφ j p.2).continuous hH).symm
  rw [double_product hπ.continuous hφ.continuous hH]
  have e : ∀ᵐ q : Point 2 × Point 2 ∂volume.prod volume,
      ENNReal.ofReal (π q.1)*(ENNReal.ofReal (φ q.2)*ENNReal.ofReal (H q.1 q.2)) = liminf (fun j => f j q) atTop := by
    filter_upwards [ae_off_diagonal] with q hq
    have hz : Tendsto (fun j : ℕ => (5:ℝ)/2^j) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 5
      rw [mul_zero] at this
      refine this.congr fun j => ?_
      rw [one_div,inv_pow]; rfl
    refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
    filter_upwards [hz.eventually (gt_mem_nhds (dist_pos.mpr hq))] with j hj
    simp only [f,← mul_assoc]
    rw [← Finset.sum_mul,← ENNReal.ofReal_mul (hπ.nonneg q.1),← pairs_eq hπ hφ hr hj,
      ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg ((cut_spread hπ j p.1).nonneg _) ((cut_spread hφ j p.2).nonneg _)]
    refine congrArg (·*_) (Finset.sum_congr rfl fun p _ => ?_)
    rw [ENNReal.ofReal_mul ((cut_spread hπ j p.1).nonneg _)]
  rw [lintegral_congr_ae e]
  exact (lintegral_liminf_le hf).trans (liminf_le_of_frequently_le' (.of_forall hi))

/-- A form on the lattice with a nonnegative kernel. -/
def kernelSum (Λ : Finset Site) (n : ℕ) (K : ↥Λ → ↥Λ → ℝ) (π φ : Point 2 → ℝ) : ℝ :=
  ∑ x, ∑ y, π (point n x.val)*φ (point n y.val)*K x y

/-- Finitely many pairs of cells cost at most the full form. -/
theorem kernel_pairs {Λ : Finset Site} {n : ℕ} {K : ↥Λ → ↥Λ → ℝ} (hK : ∀ x y, 0 ≤ K x y) (hπ : Spread r π) (hφ : Spread r φ)
    (hr : r ≤ L) (T : Finset (Site × Site)) (hT : T ⊆ box (L*2^j) ×ˢ box (L*2^j)) :
    ∑ p ∈ T, kernelSum Λ n K (cut j π p.1) (cut j φ p.2) ≤ kernelSum Λ n K π φ := by
  simp only [kernelSum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (pairs_le hπ hφ hr T hT) (hK x y)

/-- One box at every scale for a property which holds in all large boxes. -/
theorem one_box {v : ι → ℕ} (hv : Tendsto v U atTop) {Q : ι → Finset Site → Prop} (h : ∀ᶠ i in U, ∀ᶠ Λ in atTop, Q i Λ) :
    ∃ Λ₀ : ι → Finset Site, ∀ᶠ i in U, ∀ Λ, Λ₀ i ⊆ Λ → Q i Λ := by
  obtain ⟨Λ₀,h₀⟩ := Lattice.boxes hv (fun _ : ℕ => Q) fun _ => h
  exact ⟨Λ₀,h₀ 0⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
