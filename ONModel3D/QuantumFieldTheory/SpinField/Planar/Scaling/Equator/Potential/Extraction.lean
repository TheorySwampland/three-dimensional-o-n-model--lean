module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Reading
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Choose

/-! Select all integer time windows and all fixed angular bands
on one sequence of physical realizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

/-- Pass to a subsequence of realizations while keeping the fixed
aperture on the outside of the iterated limit. -/
theorem reindex {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    Tendsto (fun z : ℕ × ℕ => (z.1, σ z.2)) angles angles := by
  intro s hs
  exact eventually_curry_iff.mpr ((eventually_curry_iff.mp hs).mono
    fun _ h => hσ.eventually h)

private theorem rows {ι : Type*} [Countable ι] (v : ι → ℕ → ℝ)
    (hb : ∀ j, ∃ C : ℝ, ∀ᶠ i in atTop, |v j i| ≤ C) :
    ∃ (σ : ℕ → ℕ) (g : ι → ℝ), StrictMono σ ∧
      ∀ j, Tendsto (v j ∘ σ) atTop (𝓝 (g j)) := by
  choose C hC using hb
  let u (i : ℕ) (j : ι) := if |v j i| ≤ C j then v j i else 0
  have hu (i : ℕ) : u i ∈ univ.pi (fun j => Icc (-(C j)) (C j)) := by
    intro j _
    apply abs_le.mp
    unfold u
    split
    · assumption
    · obtain ⟨k,hk⟩ := (hC j).exists
      rw [abs_zero]
      exact (abs_nonneg _).trans hk
  have hc : IsCompact (univ.pi (fun j => Icc (-(C j)) (C j))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g, _, σ, hσ, hlim⟩ := hc.tendsto_subseq hu
  refine ⟨σ, g, hσ, fun j => (tendsto_pi_nhds.mp hlim j).congr' ?_⟩
  filter_upwards [hσ.tendsto_atTop.eventually (hC j)] with i hi
  exact ite_eq_left hi

private theorem iterated {v : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {c : ℝ}
    (hf : ∀ᶠ j in atTop, Tendsto (v j) atTop (𝓝 (g j)))
    (hg : Tendsto g atTop (𝓝 c)) :
    Tendsto (fun z : ℕ × ℕ => v z.1 z.2) angles (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_curry_iff.mpr ?_
  filter_upwards [hf, Metric.tendsto_nhds.mp hg _ (half_pos he)] with j hj hj'
  filter_upwards [Metric.tendsto_nhds.mp hj _ (half_pos he)] with i hi
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hi hj').trans_eq (add_halves _))

/-- The scalar diagonal entries need only be bounded on the late
part of each fine fixed angle. -/
theorem diagonal_subsequence {v : ℕ → ℕ → ℝ} {C : ℝ}
    (ho : ∀ i j, i ≤ j → ∀ k, v j k ≤ v i k)
    (hb : ∀ᶠ j in atTop, ∀ᶠ k in atTop, |v j k| ≤ C) :
    ∃ (σ : ℕ → ℕ) (c : ℝ), StrictMono σ ∧
      Tendsto (fun z : ℕ × ℕ => v z.1 (σ z.2)) angles (𝓝 c) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  let u j := v (max N j)
  have hu (j : ℕ) : ∃ B, ∀ᶠ i in atTop, |u j i| ≤ B := ⟨C, hN _ (le_max_left _ _)⟩
  obtain ⟨σ, g, hσ, hg⟩ := rows u hu
  have hanti : Antitone g := fun i j hij => le_of_tendsto_of_tendsto' (hg j) (hg i)
    fun k => ho _ _ (max_le_max le_rfl hij) (σ k)
  have hbelow : BddBelow (range g) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact ge_of_tendsto (hg j) ((hσ.tendsto_atTop.eventually
      (hN _ (le_max_left N j))).mono fun _ h => (abs_le.mp h).1)
  refine ⟨σ, _, hσ, iterated (v := fun j i => v j (σ i))
    ?_ (tendsto_atTop_ciInf hanti hbelow)⟩
  filter_upwards [eventually_ge_atTop N] with j hj
  simpa only [u, max_eq_right hj, Function.comp_def] using hg j

/-- Integrated work is nonnegative, and each finite sum over aperture
bands is eventually bounded. The bound can depend on the time window. -/
structure Work (w : ℕ → ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ a j i, 0 ≤ w a j i
  finite : ∀ a, ∃ C : ℝ, ∀ k : ℕ, ∀ᶠ i in atTop, ∑ j ∈ Finset.range k, w a j i ≤ C

/-- The same extraction works for all the integer windows. No
interchange of the mesh and aperture limits is required. -/
theorem Work.subsequence {w : ℕ → ℕ → ℕ → ℝ} (h : Work w) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ a, Tendsto (fun z : ℕ × ℕ => w a z.1 (σ z.2)) angles (𝓝 0) := by
  let u (q : ℕ × ℕ) := w q.1 q.2
  have hb (q : ℕ × ℕ) : ∃ C : ℝ, ∀ᶠ i in atTop, |u q i| ≤ C := by
    obtain ⟨C, hc⟩ := h.finite q.1
    refine ⟨C, ?_⟩
    filter_upwards [hc (q.2 + 1)] with i hi
    rw [abs_of_nonneg (h.nonneg _ _ _)]
    exact (Finset.single_le_sum (f := fun j => w q.1 j i)
      (fun _ _ => h.nonneg _ _ _) (Finset.mem_range.mpr (Nat.lt_succ_self q.2))).trans hi
  obtain ⟨σ, g, hσ, hg⟩ := rows u hb
  refine ⟨σ, hσ, fun a => ?_⟩
  obtain ⟨C, hc⟩ := h.finite a
  have hs : Summable (fun j => g (a, j)) := by
    apply summable_of_sum_range_le (fun j => ge_of_tendsto' (hg (a, j))
      fun i => h.nonneg a j (σ i)) (c := C)
    intro k
    exact le_of_tendsto (tendsto_finsetSum (Finset.range k) (fun j _ => hg (a, j)))
      (hσ.tendsto_atTop.eventually (hc k))
  exact iterated (v := fun j i => w a j (σ i)) (.of_forall fun j => hg (a, j))
    hs.tendsto_atTop_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
