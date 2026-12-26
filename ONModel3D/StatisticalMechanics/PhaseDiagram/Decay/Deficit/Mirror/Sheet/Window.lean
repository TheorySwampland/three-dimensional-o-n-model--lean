module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet.Placement

/-! Disjoint slabs for the retained insertions. The remaining readings can share any number of layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet

open Finset

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Mirror.Insert (Rule Probe)
open Source (Within Steep Cancels moved gain)

variable {ι α : Type} {R : Rule ι α}

variable {κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {D C : Finset κ} {hit : ι → Finset κ} {s : Finset ι}

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal}
  {M : Motion R} {F : (ι → α) → κ → SpinConfiguration N → ℝ}
  {G : κ → SpinConfiguration N → ℝ} {H : κ → ℝ} {q : ι → α → ℝ} {z : ι → α}

/-- The intervals for the moving insertions and the actual intervals for all physical readings. -/
structure Window (ι κ α : Type) where
  u : ι → ℤ
  v : ι → ℤ
  p : (ι → α) → κ → ℤ
  q : (ι → α) → κ → ℤ

/-- Common gap hypotheses along a single direction. -/
structure Clear (M : Motion R) (hit : ι → Finset κ) (D : Finset κ) (W : Window ι κ α) : Prop where
  order : ∀ i, 0 < M.order i
  size : ∀ i, gain * M.radius i ≤ M.gap i
  pos : ∀ i, 0 < M.gap i
  interval : ∀ i, W.u i ≤ W.v i
  disjoint : ∀ i j, i ≠ j →
    W.v i + M.gap i ≤ W.u j - M.gap j ∨ W.v j + M.gap j ≤ W.u i - M.gap i
  apart : ∀ z ∈ Fintype.piFinset R.nodes, ∀ i, ∀ k ∈ D, k ∉ hit i →
    W.q z k ≤ W.u i - M.gap i ∨ W.v i + M.gap i ≤ W.p z k

structure Fits (M : Motion R) (hit : ι → Finset κ) (D : Finset κ) (W : Window ι κ α)
    (n : Normal) (F : (ι → α) → κ → SpinConfiguration N → ℝ) (G : κ → SpinConfiguration N → ℝ)
    (H : κ → ℝ) : Prop where
  placed : Placement M hit D F G
  clear : Clear M hit D W
  shifted : ∀ z ∈ Fintype.piFinset R.nodes, ∀ k ∈ D, Within n (W.p z k) (W.q z k) (F z k)
  original : ∀ i, ∀ k ∈ D, k ∈ hit i → Within n (W.u i) (W.v i) (G k)
  bound : ∀ z ∈ Fintype.piFinset R.nodes, ∀ k ∈ D, ∀ σ, |F z k σ| ≤ H k
  bound' : ∀ k ∈ D, ∀ σ, |G k σ| ≤ H k

variable {W : Window ι κ α}

omit [DecidableEq κ] in
theorem Fits.subset (h : Fits M hit D W n F G H) (hc : C ⊆ D) :
    Fits M hit C W n F G H :=
  ⟨h.placed.subset hc, { h.clear with apart := fun z hz i k hk => h.clear.apart z hz i k (hc hk) },
    fun z hz k hk => h.shifted z hz k (hc hk), fun i k hk => h.original i k (hc hk),
    fun z hz k hk => h.bound z hz k (hc hk), fun k hk => h.bound' k (hc hk)⟩

theorem Fits.joint (h : Fits M hit D W n F G H) (i : ι) :
    Within n (W.u i) (W.v i) (joint G hit D i) :=
  within_prod fun k hk => h.original i k (mem_inter.1 hk).1 (mem_inter.1 hk).2

theorem Fits.joint_bound (h : Fits M hit D W n F G H) (i : ι) (σ : SpinConfiguration N) :
    |Sheet.joint G hit D i σ| ≤ ∏ k ∈ D ∩ hit i, H k := by
  rw [Sheet.joint, Finset.prod_apply, abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk => h.bound' k (mem_inter.1 hk).1 σ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet
end
