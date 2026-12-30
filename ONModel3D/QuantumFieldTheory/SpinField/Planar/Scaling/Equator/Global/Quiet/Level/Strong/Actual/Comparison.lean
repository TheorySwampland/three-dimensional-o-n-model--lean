module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Actual.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Quantum.State
import Mathlib.Tactic.Linarith

/-! A bound on the two pinned information terms at fixed spacing and
box controls every matrix output at the physical limit. The common
partner cancels before taking any limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter MeasureTheory StatisticalMechanics
open Equator.Loop.Time.Light
open Equator.Plane (layer data block)
open Condition.Quantum (state state_apply state_norm record converges)
open Condition.Turn (ensemble tilted)
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification
open scoped Topology ENNReal

def RecordCost {n : ℕ} (f : ↥(box n) → ℝ) (A Q R : Finset Sweep.Site) (K : ℝ) : Prop :=
  ∃ Z X W₀ W₁, Slit (layer n) Z A X W₀ W₁ ∧ Q = X ∪ W₁ ∪ W₀ ∧ R = X ∪ Z ∧
    Partition.info (record f) Z W₀ ((layer n \ Z) \ (X ∪ W₁ ∪ W₀)) + Partition.info (record f) Z W₁ (X ∪ A) ≤ K

theorem RecordCost.output {n : ℕ} {f : ↥(box n) → ℝ} {A Q R : Finset Sweep.Site}
    {K L : ℝ} (h : RecordCost f A Q R K) (hl : K < L) (d : ℕ) [NeZero d] :
    ∀ᶠ k : ℕ in atTop,
      ∀ u : unitary (Space (Fin d) (LatticeSpace (block k (layer n))) →L[ℂ]
        Space (Fin d) (LatticeSpace (block k (layer n)))),
      u.val ∈ ampli (Fin d) (regionWithin (block k (layer n)) (block k A)) →
      output u (Wave.full (data (ensemble (tilted f))) (block k (layer n)))
          (regionWithin (block k (layer n)) (block k Q)) -
        output u (Wave.full (data (ensemble (tilted f))) (block k (layer n)))
          (regionWithin (block k (layer n)) (block k R)) ≤ L := by
  obtain ⟨Z,X,W₀,W₁,hs,rfl,rfl,hb⟩ := h
  have hc := converges f (layer n)
  have ht := (hc.info_limit Z W₀ ((layer n \ Z) \ (X ∪ W₁ ∪ W₀))).add
    (hc.info_limit Z W₁ (X ∪ A))
  filter_upwards [ht.eventually_lt_const (hb.trans_lt hl)] with k hk u hu
  exact (hs.stage_output (data (ensemble (tilted f))) k hu).trans hk.le

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}

theorem mesh_digits (hV : (V : Filter Index) ≤ mesh U) :
    Tendsto (fun p : Index => p.2.2) V atTop := by
  intro s hs
  exact hV (eventually_mesh.mpr (.of_forall fun _ => .of_forall fun _ => hs))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {Ω : H} {A B C : VonNeumannAlgebra H} {K : ℝ}
    {P Q R : Patch} {f : ℕ → ∀ n : ℕ, ↥(box n) → ℝ}

def Comparison (Ω : H) (A B C : VonNeumannAlgebra H) (K : ℝ) : Prop :=
  ∀ F, Factor F → F ≤ A → mutualInfo Ω F B - mutualInfo Ω F C ≤ K

theorem Local.record_bound (hV : (V : Filter Index) ≤ mesh U)
    (ha : Local J A (sampled P)) (hb : Matches J B (sampled Q)) (hc : Matches J C (sampled R))
    (hΩ : ‖Ω‖ = 1) (he : Ultra.vector V (state f) = J Ω) (hba : Apart B A) (hca : Apart C A)
    (hk : ∀ᶠ i in U, ∀ᶠ n in atTop, RecordCost (f i n) (P i n) (Q i n) (R i n) K) :
    Comparison Ω A B C K := by
  intro F hf hF
  obtain ⟨d,hd,⟨e⟩⟩ := id hf
  let _ : NeZero d := ⟨hd⟩
  obtain ⟨u,hu,ht⟩ := ha.output_limit (mesh_digits hV) (state_norm f) hΩ he e hF
  have hh := (ht B _ hb (hba.mono le_rfl hF)).sub (ht C _ hc (hca.mono le_rfl hF))
  by_contra! h
  obtain ⟨L,hl,hl'⟩ := exists_between h
  have he' : ∀ᶠ p in V, output (u p) ((state f).val p) (sampled Q p) -
      output (u p) ((state f).val p) (sampled R p) ≤ L := by
    apply Filter.Eventually.filter_mono hV
    rw [eventually_mesh]
    filter_upwards [hk] with i hi
    filter_upwards [hi] with n hn
    filter_upwards [hn.output hl d] with k hk
    exact hk (u (i,n,k)) (hu (i,n,k))
  obtain ⟨_,hlt,hle⟩ := ((hh.eventually_const_lt hl').and he').exists
  exact hlt.not_ge hle

theorem Comparison.limit {v : ℕ → H} (hΩ : ‖Ω‖ = 1) (hv : Tendsto v atTop (𝓝 Ω))
    (hn : ∀ i, ‖v i‖ = 1) (hba : Apart B A) (hca : Apart C A)
    (h : ∀ᶠ i in atTop, Comparison (v i) A B C K) :
    Comparison Ω A B C K := by
  intro F hf hF
  refine le_of_tendsto ((hf.mutual_tendsto hΩ (hba.mono le_rfl hF).symm hv hn).sub
    (hf.mutual_tendsto hΩ (hca.mono le_rfl hF).symm hv hn)) ?_
  exact h.mono fun _ hi => hi F hf hF

theorem Comparison.charge (h : Comparison Ω A B C K) (D : VonNeumannAlgebra H) :
    chargeAt Ω D B A ≤ chargeAt Ω D C A + ENNReal.ofReal K := by
  refine chargeAt_le fun F hf hF =>
    le_trans ?_ (add_le_add (change_le hf hF Ω D C) le_rfl)
  unfold change
  exact (ENNReal.ofReal_le_ofReal (by linarith only [h F hf hF] :
    mutualInfo Ω F B - mutualInfo Ω F D ≤ mutualInfo Ω F C - mutualInfo Ω F D + K)).trans
      ENNReal.ofReal_add_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
