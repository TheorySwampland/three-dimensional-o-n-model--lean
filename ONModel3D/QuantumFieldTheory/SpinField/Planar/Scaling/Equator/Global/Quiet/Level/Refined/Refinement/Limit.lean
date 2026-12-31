module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Estimate
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity

/-! Summable local strip costs, after division by the width,
give convergence along refinements of a physical reading. Both the
angular list and the auxiliary cover may change at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement

open Set Metric
open Refined.Cell (tile tile_mem border code code_mem pack pack_tiles algebra index Resolves)
open Refined.Parity (Tested)

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {A E : Set ℂ} {D : ι → Set ℂ} {F : κ → Set ℂ} {j : ι → κ} {z : ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Reading (Detects Mesh value)
open Refined.Cell (envelope sheets Fine wide)
open Refined.Transverse (Circles)
open Refined.Valuation (Grid edge)

variable {G : Ground H} {s a b u r : ℝ} {x Ω : H}
    {f : Finset (Finset ι) → ℝ} {g : Finset (Finset κ) → ℝ}

open Filter Topology
open scoped Topology

variable {step err : ℕ → ℝ}

theorem converges {K : ℝ} {v : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, 0 < step n ∧ |v n-v (n+1)| * step n ≤ K*err n)
    (hs : Summable fun n => err n / step n) :
    ∃ l : ℝ, Tendsto v atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  refine Summable.of_norm_bounded_eventually_nat (hs.mul_left K) ?_
  filter_upwards [h] with n hn
  rw [Real.norm_of_nonneg dist_nonneg,Real.dist_eq,← mul_div_assoc]
  exact (le_div_iff₀ hn.1).mpr hn.2

variable [TopologicalSpace.SeparableSpace H]
    {L : ℕ → Type*} [∀ n, DecidableEq (L n)] [∀ n, Fintype (L n)]
    {Y : ∀ n, L n → Set ℂ} {l : ∀ n, Finset (Finset (L n)) → ℝ}

theorem limit (w : Seamless (planeNet G.net)) (h : Corner.Circles G) (hs : 0 < s)
    (hy : Detects (planeNet G.net) x) (hv : Detects (planeNet G.net) G.vacuum)
    (he : Circles (frontier E))
    (hseq : ∀ᶠ n in atTop, Mesh (placed (planeNet G.net) s) x G.vacuum u (step n) (Y n) (l n) ∧
      (∀ i, Circles (frontier (Y n i))) ∧ Fine (tile (envelope u) (Y n)) (step n/8/4) ∧
      Resolves (envelope u) (Y n) E)
    (hc : ∀ᶠ n in atTop, step n ≤ 2*step (n+1) ∧ step (n+1) ≤ 2*step n ∧
      0 ≤ err n ∧ Rates (placed (planeNet G.net) s) x G.vacuum u
        (Y n) (step n) (Y (n+1)) (step (n+1)) E (err n))
    (hr : Summable fun n => err n / min (step n) (step (n+1))) :
    ∃ v : ℝ, Tendsto (fun n =>
      Reading.value (placed (planeNet G.net) s) x G.vacuum u (step n) (Y n) (l n) E) atTop (𝓝 v) := by
  obtain ⟨C,_,hC⟩ := length_exists he
  refine converges (K := C * Boundary.multiplier 40 40) ?_ hr
  filter_upwards [hseq,(tendsto_add_atTop_nat 1).eventually hseq,hc] with n h₁ h₂ h₃
  obtain ⟨m,hm,hf,hd⟩ := h₁
  obtain ⟨k,hk,hg,he⟩ := h₂
  exact ⟨lt_min m.step k.step,estimate w h hs m k hm hk hf hg hy hv h₃.1 h₃.2.1 hd he hC
    h₃.2.2.1 h₃.2.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement
