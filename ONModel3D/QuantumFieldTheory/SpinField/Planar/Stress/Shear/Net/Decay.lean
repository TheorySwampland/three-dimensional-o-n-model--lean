module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Decay.Observation

/-! Uniform error for the original lattice, before phase and frame
averaging. A tuple carries two tables of at most cubic dimension and
the comparison of their conditional means costs four powers of this
dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain

open NonGaussian MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Fixed.Construction Fixed.Construction.Mesh Posterior Root.Trim

variable {ν : Grid.Law} {W : Grid.Window} {k ℓ : ℕ} {L M E d : ℝ}

def pairCost (W : Grid.Window) (k : ℕ) : ℝ :=
  Cluster.meanCost (Signal.rate (Grid.Net.variancePrice W k))
    (max 2 (Grid.Net.variancePrice W k)) * (2 * Grid.Net.capacity k) ^ 4

theorem pairCost_pos (W : Grid.Window) (k : ℕ) : 0 < pairCost W k :=
  mul_pos (Cluster.meanCost_pos (Signal.rate_pos _)
    ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)))
    (pow_pos (mul_pos zero_lt_two (Grid.Net.capacity_pos _)) _)

theorem meanPrice_le_pairCost (W : Grid.Window) (hk : 4 ≤ (k : ℝ))
    (hL : 1 ≤ L) (hle : L ≤ M) (E : ℝ) :
    meanPrice (Grid.Net.Index k M) (Grid.Net.Index k L)
      (Signal.rate (Grid.Net.variancePrice W k)) (max 2 (Grid.Net.variancePrice W k)) E ≤
      pairCost W k * M ^ 12 * Real.sqrt E := by
  have hk' : 1 ≤ (k : ℝ) := by linarith
  have ha := Grid.Net.channels hk' (hL.trans hle)
  have hb := (Grid.Net.channels hk' hL).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hL) hle 3) (Grid.Net.capacity_pos k).le)
  have hd := add_nonneg (Grid.dimension_pos (Grid.Net.Index k M)).le
    (Grid.dimension_pos (Grid.Net.Index k L)).le
  have hp := pow_le_pow_left₀ hd (add_le_add ha hb) 4
  unfold meanPrice pairCost
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (Cluster.meanCost_pos (Signal.rate_pos _)
      ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _))).le)
    (Real.sqrt_nonneg E)).trans_eq ?_
  ring

theorem measurable_row (W : Grid.Window) (ν : Grid.Law) (k : ℕ) (d : ℝ)
    (ℓ : ℕ) (L : ℝ) (x : Point 2) (g : SpinGroup 3) :
    Grid.MeasurablePlan L (row W ν k d ℓ L x g) :=
  (Grid.Net.measurable_table W ν (Grid.heights k d) k ℓ L).comp
    (g := fun η : Height.Label => (x,g,η))
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Frozen-phase comparison for a single tuple. No sum over tagged sites
or affine weights is needed for the mixed conditional means. -/
theorem pair_bound (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k : ℝ))
    (hL : 1 ≤ L) (hle : L ≤ M) (hℓ : 4 ≤ (ℓ : ℝ))
    (h : ∀ (x : Point 2) (g : SpinGroup 3) (n : ℕ), n = 2 ∨ n = 3 →
      MeanClose Height.law.toMeasure (row W ν k d ℓ M x g) (row W ν k d ℓ L x g)
        (Grid.Net.includeIndex k hle) ν L n E ∧
      MeanTail Height.law.toMeasure (row W ν k d ℓ M x g) ν M L n E) :
    Estimate ν W k d ℓ hle (pairCost W k * M ^ 12 * Real.sqrt E) := by
  intro x g n hn
  obtain ⟨hclose,htail⟩ := h x g n hn
  have hc := Signal.rate_pos (Grid.Net.variancePrice W k)
  have hB : 1 ≤ max 2 (Grid.Net.variancePrice W k) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have hr (R : ℝ) (η : Height.Label) :=
    Grid.Net.regular_table W (Grid.heights k d) hν hk hℓ R (x,g,η)
  have hi (R : ℝ) (η : Height.Label) : IntegrableTable ν (row W ν k d ℓ R x g η) :=
    integrableTable (hr R η) hc hB
  have hm := measurable_row W ν k d ℓ M x g
  have hu := measurable_row W ν k d ℓ L x g
  constructor
  · intro i hx b
    have hh := charge_drift (e := Grid.Net.includeIndex k hle) (P := fun _ => True) hm hu hc hB
      (fun η => (hr M η).signal ν (Or.inl rfl)) (fun η => (hr M η).velocity)
      (fun η => (hr L η).signal ν (Or.inl rfl)) (fun η => (hr L η).velocity)
      (fun η => (Grid.Net.trim_table W ν (Grid.heights k d) hk hℓ hL hle (x,g,η)).signal)
      i b (hclose i hx b)
    refine le_trans ?_ (meanPrice_le_pairCost W hk hL hle E)
    exact integral_of_charge hh (fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun η => meanMixed_le_drift (Grid.Net.includeIndex k hle) (hi M η) (hi L η) i b)
  · intro i hx b
    have hd : Grid.dimension (Grid.Net.Index k M) ≤ Grid.dimension (Grid.Net.Index k M) +
        Grid.dimension (Grid.Net.Index k L) := le_add_of_nonneg_right (Grid.dimension_pos _).le
    have hh := Split.charge (P := fun _ => True) (htail i hx) hm hc hB
      (fun η => (hr M η).signal ν (Or.inl rfl)) (fun η => (hr M η).velocity) hd b
    refine le_trans ?_ (meanPrice_le_pairCost W hk hL hle E)
    exact integral_of_charge hh (fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun η => meanMixed_le_absolute (hi M η) i b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain
end
