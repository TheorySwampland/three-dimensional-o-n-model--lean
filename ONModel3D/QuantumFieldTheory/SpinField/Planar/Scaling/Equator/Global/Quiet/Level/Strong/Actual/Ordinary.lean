module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Actual.Comparison
public import UniqueCFT.Entropy.Pulse.Short.Buffer

/-! Bounds without a prior record pass first to each physical matrix
probe. For an approximable region they also imply integrability and
the same bound on its full mutual information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter MeasureTheory StatisticalMechanics
open Equator.Loop.Time.Light
open Equator.Plane (data stage layer block_mono block_disjoint block_empty stage_info)
open Condition.Turn (ensemble tilted)
open Condition.Quantum (state state_norm record converges)
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {Ω : H} {A B : VonNeumannAlgebra H} {K : ℝ}
    {P Q : Patch} {f : ℕ → ∀ n : ℕ, ↥(box n) → ℝ}

def Ordinary (Ω : H) (A B : VonNeumannAlgebra H) (K : ℝ) : Prop :=
  ∀ F, Factor F → F ≤ A → mutualInfo Ω F B ≤ K

theorem sampled_eq (p : Index) (h : P p.1 p.2.1 ⊆ layer p.2.1) :
    sampled P p = Region (block_mono (le_refl p.2.2) h) :=
  regionWithin_eq _

theorem sampled_finite (hP : ∀ i n, P i n ⊆ layer n) (hQ : ∀ i n, Q i n ⊆ layer n)
    (hd : ∀ i n, Disjoint (P i n) (Q i n)) (f : ℕ → ∀ n : ℕ, ↥(box n) → ℝ) (p : Index) :
    FiniteInfo ((state f).val p) (sampled P p) (sampled Q p) := by
  rw [sampled_eq (P := P) p (hP _ _),sampled_eq (P := Q) p (hQ _ _)]
  exact (Region.factor _).integrable (state_norm f p) (Region.apart (block_disjoint _ (hd _ _)))

theorem Local.ordinary (hV : (V : Filter Index) ≤ mesh U)
    (ha : Local J A (sampled P)) (hb : Local J B (sampled Q))
    (hΩ : ‖Ω‖ = 1) (he : Ultra.vector V (state f) = J Ω) (hab : Apart A B)
    (hP : ∀ i n, P i n ⊆ layer n) (hQ : ∀ i n, Q i n ⊆ layer n)
    (hd : ∀ i n, Disjoint (P i n) (Q i n))
    (hk : ∀ᶠ i in U, ∀ᶠ n in atTop, Partition.info (record (f i n)) ∅ (P i n) (Q i n) ≤ K) :
    Ordinary Ω A B K := by
  intro F hf hF
  by_contra! h
  obtain ⟨L,hl,hl'⟩ := exists_between h
  have hh := (ha.mono hF).mutual_lower (mesh_digits hV) hb he (state_norm f)
    (hf.integrable hΩ (hab.mono hF le_rfl)) (sampled_finite hP hQ hd f) hl'
  have hb' : ∀ᶠ p in V, mutualInfo ((state f).val p) (sampled P p) (sampled Q p) ≤ L := by
    apply Filter.Eventually.filter_mono hV
    rw [eventually_mesh]
    filter_upwards [hk] with i hi
    filter_upwards [hi] with n hn
    have ht := (converges (f i n) (layer n)).info_limit ∅ (P i n) (Q i n)
    filter_upwards [ht.eventually_lt_const (hn.trans_lt hl)] with k hk
    have hv : Partition.info (stage (data (ensemble (tilted (f i n)))) (layer n) k)
        ∅ (P i n) (Q i n) < L := hk
    rw [stage_info,block_empty] at hv
    rw [sampled_eq (P := P) (i,n,k) (hP i n),sampled_eq (P := Q) (i,n,k) (hQ i n)]
    exact (Region.full_info (data (ensemble (tilted (f i n))))
      (block_mono (le_refl k) (hP i n)) (block_mono (le_refl k) (hQ i n))
      (block_disjoint k (hd i n))).le.trans hv.le
  obtain ⟨_,hlt,hle⟩ := (hh.and hb').exists
  exact hlt.not_ge hle

theorem Ordinary.limit {v : ℕ → H} (hΩ : ‖Ω‖ = 1) (hv : Tendsto v atTop (𝓝 Ω))
    (hn : ∀ i, ‖v i‖ = 1) (hab : Apart A B)
    (h : ∀ᶠ i in atTop, Ordinary (v i) A B K) : Ordinary Ω A B K := by
  intro F hf hF
  refine le_of_tendsto (hf.mutual_tendsto hΩ (hab.mono hF le_rfl) hv hn) ?_
  exact h.mono fun _ hi => hi F hf hF

theorem Ordinary.finite (h : Ordinary Ω A B K) (hΩ : ‖Ω‖ = 1) (hab : Apart A B)
    (ha : Approximable A) : FiniteInfo Ω A B ∧ mutualInfo Ω A B ≤ K := by
  have hi := (Pulse.Short.finite_of_matrices (C := K) hΩ ha hab (fun {F} => h F)).swap
    hΩ hab.symm
  obtain ⟨S,hS⟩ := ha
  exact ⟨hi,le_of_tendsto (hi.tendsto_inner_left hΩ hab (hS.inner Ω))
    (.of_forall fun n => h (S n) (hS.factor n) (hS.subset n))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
