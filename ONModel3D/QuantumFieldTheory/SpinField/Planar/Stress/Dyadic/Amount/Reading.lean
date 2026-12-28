module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Locate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Count

/-!
# Cost of a single mixed-grid root

A deterministic bound keeps the integral over plans defined for each
spin configuration. The separate sixth-moment bound is polynomial in
the cutoff depth and independent of the lattice spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

open Grid (dimension scorePrice noiseMoment)

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {ω : Sample} {i : Label}
    {r : ℕ} {S : Finset Label} {M : ℝ}

def signalCap (ν : Grid.Law) (r : ℕ) : ℝ :=
  let cost := fun b => (box r).card * (W.price N.k * Grid.normalization ν (N.length b))
  max (cost false) (cost true)

theorem signal_bound (ν : Grid.Law) (ω : Sample) (i : Label) (S : Finset Label)
    (hi : i ∈ S) (r : ℕ) (u : ↥S × Fin 2) (σ : SpinConfiguration 2) :
    |(N.located W ν ω i S hi r (N.point ω)).signal u σ| ≤ N.signalCap W ν r := by
  refine (W.channel_bound ν r (by linarith [N.hk] : 1 ≤ (N.k : ℝ))
    (N.length u.1.val.1) ω.1 (N.height_le ω u.1) (N.point ω u.1) none u.2 σ).trans ?_
  unfold signalCap
  cases u.1.val.1
  · exact le_max_left _ _
  · exact le_max_right _ _

def pointPrice (k : ℕ) (W : Grid.Window) (L : ℝ) : ℝ :=
  2 * scorePrice (rate k W) (budget k W) * 5 ^ 3 * capacity k ^ 7 *
    (1 + L ^ 12 + noiseMoment)

theorem pointPrice_pos (k : ℕ) (L : ℝ) : 0 < pointPrice k W L := by
  have hs := Grid.scorePrice_pos (rate_pos W k) (budget_one W k)
  have hc := capacity_pos k
  have hn := Grid.noiseMoment_nonneg
  unfold pointPrice
  positivity

def rootPrice (k : ℕ) (W : Grid.Window) : ℝ :=
  Grid.momentPrice (rate k W) (budget k W) (capacity k) 6

theorem rootPrice_pos (k : ℕ) : 0 < rootPrice k W :=
  Grid.momentPrice_pos (rate_pos W k) (budget_one W k) (capacity_pos k) 6

private theorem fixed_bound {I : Type} [Fintype I] {k : ℕ}
    (hM : 1 ≤ M) (hd : dimension I ≤ capacity k * M ^ 3) (L : ℝ) :
    2 * Grid.cost (rate k W) (budget k W) M I (L ^ 12) ≤ pointPrice k W L * M ^ 24 := by
  have hs := Grid.scorePrice_pos (rate_pos W k) (budget_one W k)
  have hn := Grid.noiseMoment_nonneg
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Grid.dimension_pos I).le hd 7)
    (by positivity : 0 ≤ 2 * scorePrice (rate k W) (budget k W) * M ^ 3 *
      5 ^ 3 * (1 + L ^ 12 + noiseMoment))
  unfold Grid.cost Grid.factor pointPrice
  exact le_trans (le_of_eq (by ring)) (le_trans h (le_of_eq (by ring)))

private theorem centered_estimate {I : Type} [Fintype I] {k : ℕ} {T : Grid.Table I}
    {L : ℝ} (h : Grid.Regular ν r (rate k W) (budget k W) T)
    (hM : 1 ≤ M) (hd : dimension I ≤ capacity k * M ^ 3)
    (hL : ∀ u σ, |T.signal u σ| ≤ L) (p : Part) :
    Estimate ν r (pointPrice k W L * M ^ 24) (rootPrice k W * M ^ 24)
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

def fixedCost (ν : Grid.Law) (r : ℕ) (M : ℝ) : ℝ :=
  pointPrice N.k W (N.signalCap W ν r) * M ^ 24

theorem fixedCost_nonneg (ν : Grid.Law) (r : ℕ) (M : ℝ) : 0 ≤ N.fixedCost W ν r M :=
  mul_nonneg (pointPrice_pos W _ _).le (by positivity)

theorem read_estimate (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (ha : N.anchor ω i ∈ box N.reach) (hs : S ⊆ N.cut ω i) :
    Estimate ν r (N.fixedCost W ν r M) (rootPrice N.k W * M ^ 24)
      (N.read W ν p ω i S) := by
  have hp := rootPrice_pos W N.k
  by_cases hi : i ∈ S
  · rw [N.read_eq W hν p hr ha hs hi]
    have h := centered_estimate W (N.regular_located W hν hc ω i S hi r (N.point ω))
      (N.depth_one i.1) (N.channels hc hs) (N.signal_bound W ν ω i S hi r) p
    have hm := pow_le_pow_left₀ (zero_le_one.trans (N.depth_one i.1)) (hM i.1) 24
    exact h.mono (mul_le_mul_of_nonneg_left hm (pointPrice_pos W _ _).le)
      (mul_le_mul_of_nonneg_left hm hp.le)
  · rw [read,dite_eq_right hi]
    exact Estimate.zero (N.fixedCost_nonneg W ν r M) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
