module

public import ONModel3D.StatisticalMechanics.CenterKernel.Contacts
public import ONModel3D.StatisticalMechanics.CenterKernel.Label
public import ONModel3D.StatisticalMechanics.CenterKernel.Variation

/-! The actual free columns for a fixed comparison. The label at an
interior index is the conditional mean based on the whole inner
volume, yet it reads only the last one or two layers. See
center-kernel/durable.md, lines 3–30 and latent.md, lines 3–27. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram

structure Comparison (N : ℕ+) where
  β : ℝ
  k : Fin 3
  L : ℕ
  mode : Mode
  ω : SpinConfiguration N
  τ : SpinConfiguration N

def background (N : ℕ+) : ProbabilityMeasure (SpinConfiguration N) :=
  (exists_gibbs N 0).choose

theorem background_gibbs (N : ℕ+) : IsGibbsState 0 (background N) :=
  (exists_gibbs N 0).choose_spec

variable {N : ℕ+} {δ : ℝ} {a b j j₀ : ℕ}

namespace Comparison

variable (c : Comparison N)

def left := volumeLaw c.β (first c.k c.L) 0 c.ω

def right := volumeLaw c.β (other c.k c.L c.mode) 0 c.τ

def inner (j : ℕ) := region c.k c.L c.mode j

def layer (j : ℕ) := skin c.k c.L c.mode j

def band (a b : ℕ) := strip c.k c.L c.mode a b

def gap (j : ℕ) := windowTV (c.inner j) c.left c.right

def posterior (j : ℕ) := label (background N) c.β (c.inner j)
  (first c.k c.L) (other c.k c.L c.mode)

def value (j : ℕ) := score c.left c.right (c.posterior j)

theorem inner_mono : Monotone c.inner := region_mono _ _ _

theorem cut (hj : 1 ≤ j) (hl : j+1 ≤ c.L) :
    Cut (c.inner j) (c.layer j) (c.layer (j+1)) (first c.k c.L) (other c.k c.L c.mode) :=
  columns_cut c.k c.L c.mode hj hl

theorem valid (hβ : 0 ≤ c.β) (hj : 1 ≤ j) (hl : j+1 ≤ c.L) :
    Posterior (c.inner j) c.left c.right (c.posterior j) :=
  (c.cut hj hl).posterior (background_gibbs N) hβ c.ω c.τ

theorem depends (hj : 1 ≤ j) (hl : j+1 ≤ c.L) :
    DependsOn (c.posterior j) (c.layer j : Set Site) :=
  (c.cut hj hl).depends_label _ _

theorem value_nonneg (j : ℕ) : 0 ≤ c.value j :=
  integral_nonneg fun _ => sq_nonneg _

theorem value_le (hβ : 0 ≤ c.β) (hj : 1 ≤ j) (hl : j+1 ≤ c.L) : c.value j ≤ 2 :=
  (c.valid hβ hj hl).score_le

theorem value_mono (hβ : 0 ≤ c.β) (ha : 1 ≤ a) (hab : a ≤ b) (hl : b+1 ≤ c.L) :
    c.value a ≤ c.value b :=
  (c.valid hβ ha (by omega)).score_mono (c.valid hβ (by omega) hl) (c.inner_mono hab)

theorem value_lower (hβ : 0 ≤ c.β) (hj : 1 ≤ j₀) (h₀ : j₀ ≤ j) (hl : j+1 ≤ c.L)
    (hδ : 0 < δ) (h : δ ≤ c.gap j₀) : 2 * δ^2 ≤ c.value j :=
  ((c.valid hβ hj (by omega)).lower hδ h).trans (c.value_mono hβ hj h₀ hl)

theorem layer_sub_band (ha : a ≤ j) (hb : j ≤ b) : c.layer j ⊆ c.band a b :=
  skin_sub_strip ha hb

theorem next_inside (j : ℕ) : c.layer j ∪ c.layer (j+1) ⊆ c.inner (j+1) :=
  Finset.union_subset ((skin_subset _ _ _ _).trans (c.inner_mono (Nat.le_succ _)))
    (skin_subset _ _ _ _)

end Comparison

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
