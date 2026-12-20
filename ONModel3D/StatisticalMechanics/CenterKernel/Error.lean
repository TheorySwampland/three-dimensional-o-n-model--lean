module

public import ONModel3D.StatisticalMechanics.CenterKernel.Comparison
public import ONModel3D.StatisticalMechanics.CenterKernel.Increment
public import ONModel3D.StatisticalMechanics.CenterKernel.SignalCost
public import ONModel3D.StatisticalMechanics.CenterKernel.Truncate

/-! Pointwise losses at the intermediate Gaussian observations. Their
expectations telescope, uniformly over both physical comparisons,
center-kernel/latent.md, lines 48–63. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {δ : ℝ} {a b j j₀ : ℕ}

namespace Comparison

variable (c : Comparison N)

def bonds (j : ℕ) := bridges (c.inner j) (first c.k c.L)

def record (j : ℕ) := total (N := N) (c.inner j) (c.bonds j) c.β

def guess (j : ℕ) := estimate (background N) c.β (c.inner j)
  (first c.k c.L) (other c.k c.L c.mode)

def loss (j : ℕ) (σ : SpinConfiguration N) :=
  (c.guess j).error (c.record j σ) (c.posterior j σ)

theorem record_continuous (j : ℕ) : Continuous (c.record j) := continuous_total _ _ _

theorem record_depends (hj : 1 ≤ j) (hl : j+1 ≤ c.L) :
    DependsOn (c.record j) ((c.layer j ∪ c.layer (j+1) : Finset Site) : Set Site) :=
  (c.cut hj hl).depends_total _

theorem loss_in_band (hj : 1 ≤ j) (hl : j+1 ≤ c.L) (ha : a ≤ j) (hb : j < b) :
    DependsOn (c.loss j) (c.band a b : Set Site) := by
  intro σ τ he
  have hd := c.layer_sub_band ha hb.le
  have h := Finset.union_subset hd (c.layer_sub_band (show a ≤ j+1 by omega) hb)
  unfold loss
  rw [(c.record_depends hj hl).mono (Finset.coe_subset.mpr h) he,
    (c.depends hj hl).mono (Finset.coe_subset.mpr hd) he]

theorem loss_measurable (hβ : 0 ≤ c.β) (hj : 1 ≤ j) (hl : j+1 ≤ c.L) :
    Measurable (c.loss j) :=
  (c.guess j).measurable_error (c.record_continuous j) (c.valid hβ hj hl).continuous

theorem loss_nonneg (j : ℕ) (σ : SpinConfiguration N) : 0 ≤ c.loss j σ :=
  (c.guess j).nonneg _ _

theorem loss_bound (hβ : 0 ≤ c.β) (hj : 1 ≤ j) (hl : j+1 ≤ c.L)
    (σ : SpinConfiguration N) : |c.loss j σ| ≤ 4 := by
  rw [abs_of_nonneg (c.loss_nonneg _ _)]
  exact (c.guess j).error_le _ ((c.valid hβ hj hl).bound σ)

theorem loss_le (hβ : 0 ≤ c.β) (hj : 1 ≤ j) (hl : j+2 ≤ c.L) :
    (∫ σ, c.loss j σ ∂mass c.left c.right) ≤ c.value (j+1) - c.value j := by
  have hc := c.cut hj (by omega)
  exact (hc.predicts (background_gibbs N) hβ c.ω c.τ).increment
    (c.record_continuous j) ((hc.depends_total c.β).mono (Finset.coe_subset.mpr (c.next_inside j)))
    (c.valid hβ hj (by omega)) (c.valid hβ (Nat.le_succ_of_le hj) hl)
    (c.inner_mono (Nat.le_succ _))

theorem pair_le (hβ : 0 ≤ c.β) (hj : 1 ≤ j) (hl : j+1 ≤ c.L)
    (σ τ : SpinConfiguration N) {t : ℝ} (ht : 0 < t) :
    (c.posterior j σ - c.posterior j τ)^2 ≤
      2 * c.β * (distance (c.layer j) σ τ + distance (c.layer (j+1)) σ τ) / t +
        2 * Real.exp t * (c.loss j σ + c.loss j τ) := by
  have h := (c.valid hβ hj hl).bound
  exact ((c.guess j).cutoff (c.record j σ) (c.record j τ) (h σ) (h τ) ht).trans
    (add_le_add (div_le_div_of_nonneg_right ((c.cut hj hl).signal_le hβ σ τ) ht.le) le_rfl)

end Comparison

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
