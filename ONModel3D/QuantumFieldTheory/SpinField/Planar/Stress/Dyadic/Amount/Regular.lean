module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Polynomial

/-!
# Uniform control of mixed report tables

A translational velocity changes units by at most two. This reduces
the quadratic exponential rate by a factor of four. The resulting
bounds apply both to the old root and to the same table expressed in
the cell of the newly inserted mark.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}

/-- Spacings of two adjacent report meshes differ by at most a factor of two. -/
def Comparable : Prop := ∀ b c, N.length b ≤ 2 * N.length c

theorem factor_bound (hc : N.Comparable) (i j : Label) (b : Posterior.Axis) :
    |N.factor i j b| ≤ 2 := by
  unfold factor
  split
  · rw [abs_of_nonneg (div_nonneg (N.length_pos i.1).le (N.length_pos j.1).le)]
    exact (div_le_iff₀ (N.length_pos j.1)).mpr (hc _ _)
  · norm_num

private theorem scale_control {a B t : ℝ} {X : Observable} (ha : 0 < a) (hB : 0 ≤ B)
    (h : Posterior.Controlled ν a B X) (ht : |t| ≤ 2) :
    Posterior.Controlled ν (a / 4) (4 * B) (t • X) := by
  have ht' : t ^ 2 ≤ 4 := by
    nlinarith [sq_abs t, abs_nonneg t]
  have hs : Integrable (fun σ => ((t • X) σ) ^ 2) ν.toMeasure := by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_pow] using! h.integrable_sq.const_mul (t ^ 2)
  have hd (σ : SpinConfiguration 2) :
      Real.exp (a / 4 * ((t • X) σ) ^ 2) ≤ Real.exp (a * X σ ^ 2) := by
    rw [Real.exp_le_exp,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hm := h.measurable.const_smul t
  have he := h.integrable_exp.mono_nonneg
    (f := fun σ => Real.exp (a / 4 * ((t • X) σ) ^ 2))
    (((hm.pow_const 2).const_mul _).exp.aestronglyMeasurable)
    (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall hd)
  refine ⟨hm, hs, ?_, he, (integral_mono he h.integrable_exp hd).trans
    (h.exp.trans (by linarith))⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h.sq (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right ht' hB)

def rate (k : ℕ) (W : Grid.Window) : ℝ := Signal.rate (Grid.Net.variancePrice W k) / 4

def budget (k : ℕ) (W : Grid.Window) : ℝ := 4 * max 2 (Grid.Net.variancePrice W k)

theorem rate_pos (k : ℕ) : 0 < rate k W :=
  div_pos (Signal.rate_pos _) (by norm_num)

theorem budget_one (k : ℕ) : 1 ≤ budget k W := by
  unfold budget
  linarith [le_max_left (2 : ℝ) (Grid.Net.variancePrice W k)]

theorem height_le (ω : Sample) (i : Label) : N.height ω i ≤ 2 :=
  (Height.level_mem _ _ _ _).2

/-- Reports taken in the box of radius r about a common lattice origin.
The old root still fixes the positions and units of the score. -/
def located (ν : Grid.Law) (ω : Sample) (i : Label) (S : Finset Label)
    (hi : i ∈ S) (r : ℕ) (z : Label → Point 2) : Grid.Table ↥S where
  root := ⟨i,hi⟩
  pos j := (N.length i.1)⁻¹ • (N.point ω j - N.point ω i)
  signal u := W.channel ν r N.k (N.length u.1.val.1) ω.1 (N.height ω u.1) (z u.1) none u.2
  velocity j b a := N.factor i j b •
    W.channel ν r N.k (N.length j.val.1) ω.1 (N.height ω j) (z j) (some b) a

theorem regular_located (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (ω : Sample) (i : Label) (S : Finset Label) (hi : i ∈ S)
    (r : ℕ) (z : Label → Point 2) :
    Grid.Regular ν r (rate N.k W) (budget N.k W) (N.located W ν ω i S hi r z) := by
  have hB : 0 ≤ max 2 (Grid.Net.variancePrice W N.k) :=
    le_max_of_le_left (by norm_num)
  refine ⟨by simp [located], fun _ => Signal.field_dependsOn _ _ _, ?_, ?_⟩
  · intro μ hμ u
    have hx := W.controlled_channel hν N.hk (N.length_four u.1.val.1)
      (N.height_le ω u.1) hμ ω.1 (z u.1) none u.2
    simpa only [one_smul] using! scale_control (Signal.rate_pos _) hB hx
      (by norm_num : |(1 : ℝ)| ≤ 2)
  · intro j b a
    exact scale_control (Signal.rate_pos _) hB (W.controlled_channel hν N.hk
      (N.length_four j.val.1) (N.height_le ω j) (Or.inl rfl) ω.1 (z j) (some b) a)
      (N.factor_bound hc i j b)

theorem regular (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (ω : Sample) (i : Label) (S : Finset Label) (hi : i ∈ S) :
    Grid.Regular ν N.reach (rate N.k W) (budget N.k W) (N.table W ν ω i S hi) :=
  N.regular_located W hν hc ω i S hi N.reach
    (fun j => N.point ω j - embed (N.anchor ω i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
