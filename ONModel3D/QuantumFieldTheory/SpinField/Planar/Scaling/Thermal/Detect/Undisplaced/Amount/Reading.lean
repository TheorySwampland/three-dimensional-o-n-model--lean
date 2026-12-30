module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Refresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Root

/-! The reading of one table and the integrability of its layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (p : Part)
    (r : ℕ) (ω : Sample) (k : Nets.Label) (a : Bool)

variable {ν r ω k a}

theorem layerError_integrable (hν : Row β ν) (hc : N.Comparable)
    (r : ℕ) (ω : Sample) (k : Nets.Label) (a : Bool)
    (S : Finset Nets.Label) (i : ↥S) (T : Finset Nets.Label) (j : ↥T) :
    Integrable (N.layerError W ν p r ω k a S i T j) Height.law.toMeasure :=
  (((Nets.layer_root_integrable N) W r ω k a S i hν hc p).sub
    ((Nets.layer_root_integrable N) W r ω k a T j hν hc p)).abs.integral_prod_left

theorem layerDiscrepancy_integrable (hν : Row β ν) (hc : N.Comparable)
    (r : ℕ) (ω : Sample) (k : Nets.Label) (a : Bool) (S : Finset Nets.Label) (i : ↥S) :
    Integrable (N.layerDiscrepancy W ν p r ω k a S i) Height.law.toMeasure :=
  (Nets.layerError_integrable N) W p hν hc r ω k a S i (N.focus ω S i) (N.own ω S i)

theorem layerOldCost_integrable (hν : Row β ν) (hc : N.Comparable)
    (r : ℕ) (ω : Sample) (k : Nets.Label) (a : Bool) (i : ↥(N.patch ω k)) :
    Integrable (N.layerOldCost W ν p r ω k a i) Height.law.toMeasure := by
  unfold layerOldCost
  by_cases hi : i.val ∈ N.cut ω k
  · simp only [ite_eq_left hi]
    exact ((Nets.layerDiscrepancy_integrable N) W p hν hc r ω k a _ (N.oldEntry ω k i)).add
      ((Nets.layerDiscrepancy_integrable N) W p hν hc r ω k a _ i)
  · simp only [ite_eq_right hi]
    exact (Nets.layerError_integrable N) W p hν hc r ω k a _ (N.oldEntry ω k i) _ i

variable {p}

theorem integrable_splitCost (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (r : ℕ) (ω : Sample) (k : Nets.Label) (a : Bool) :
    Integrable (fun η => N.splitCost W ν p r (replaceHeight a ω η) k) Height.law.toMeasure := by
  simp only [N.splitCost_replace]
  exact (((Nets.layerDiscrepancy_integrable N) W p hν hc r ω k a _ (N.insertEquiv ω k none)).add
    (integrable_finsetSum _ fun i _ =>
      (Nets.layerOldCost_integrable N) W p hν hc r ω k a i)).const_mul _

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

open Grid (dimension scorePrice noiseMoment)

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {ω : Sample} {i : Nets.Label}
    {r : ℕ} {S : Finset Nets.Label} {M : ℝ}

private theorem fixed_bound {I : Type} [Fintype I] {k : ℕ}
    (hM : 1 ≤ M) (hd : Grid.dimension I ≤ capacity k * M ^ 3) (L : ℝ) :
    2 * Grid.cost (Nets.rate k W) (budget k W) M I (L ^ 12) ≤ pointPrice k W L * M ^ 24 := by
  have hs := Grid.scorePrice_pos (rate_pos W k) (budget_one W k)
  have hn := Grid.noiseMoment_nonneg
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Grid.dimension_pos I).le hd 7)
    (by positivity : 0 ≤ 2 * Grid.scorePrice (Nets.rate k W) (budget k W) * M ^ 3 *
      5 ^ 3 * (1 + L ^ 12 + Grid.noiseMoment))
  unfold Grid.cost Grid.factor pointPrice
  exact le_trans (le_of_eq (by ring)) (le_trans h (le_of_eq (by ring)))

private theorem centered_estimate {I : Type} [Fintype I] {k : ℕ} {T : Grid.Table I}
    {L : ℝ} (h : Grid.Regular β ν r (Nets.rate k W) (budget k W) T)
    (hM : 1 ≤ M) (hd : Grid.dimension I ≤ capacity k * M ^ 3)
    (hL : ∀ u σ, |T.signal u σ| ≤ L) (p : Part) :
    Estimate β ν r (pointPrice k W L * M ^ 24) (rootPrice k W * M ^ 24)
      (Grid.centered ν (Grid.root ν M p T)) := by
  have ha := rate_pos W k
  have hB := budget_one W k
  have hi := (h.controlled_root ha hB hM hL p).bounded.integrable ν
  have hb := h.root_le ha hB hM hL p
  constructor
  · intro σ τ he
    exact congrArg (· - _) (h.support_root M p he)
  · intro σ
    refine (abs_sub _ _).trans (le_trans ?_ (fixed_bound W hM hd L))
    rw [two_mul]
    refine add_le_add (hb σ) (abs_integral_le_integral_abs.trans ?_)
    exact (integral_mono hi.abs (integrable_const _) hb).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  · simp only [Grid.centered]
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ,
      one_smul,sub_self]
  · intro μ hμ
    simpa only [Nat.cast_ofNat] using! h.centered_bound ha hB hM hd
      (by decide : 1 ≤ 6) hμ p

theorem read_estimate (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ha : N.anchor ω i ∈ box N.reach) (hs : S ⊆ N.cut ω i) :
    Estimate β ν r (N.fixedCost W ν r M) (rootPrice N.k W * M ^ 24)
      (N.read W ν p ω i S) := by
  have hp := rootPrice_pos W N.k
  by_cases hi : i ∈ S
  · rw [(Nets.read_eq N) W hν p hr ha hs hi]
    have h := centered_estimate W ((Nets.regular_located N) W hν hc ω i S hi r (N.point ω))
      (N.depth_one i.1) (N.channels hc hs) (N.signal_bound W ν ω i S hi r) p
    have hm := pow_le_pow_left₀ (zero_le_one.trans (N.depth_one i.1)) (hM i.1) 24
    exact h.mono (mul_le_mul_of_nonneg_left hm (pointPrice_pos W _ _).le)
      (mul_le_mul_of_nonneg_left hm hp.le)
  · rw [Nets.read,dite_eq_right hi]
    exact Estimate.zero (N.fixedCost_nonneg W ν r M) (by positivity)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
