module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.PeriodHeat
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.MultiplierBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.FrequencyVector
import Mathlib.Topology.Order.MonotoneConvergence

/-! The truncated lattice Green energies increase to a finite limit. Each
comparison uses one torus large enough for the chosen truncations. The
frequency estimate is uniform in the torus, the truncation and the number
of spin components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter StatMech.FrontierA
open scoped Topology

variable {N : ℕ+}

theorem cost_potential_mono (f : Source N) :
    Monotone fun n => cost (potential n f) := by
  intro m n hmn
  change cost (potential m f) ≤ cost (potential n f)
  obtain ⟨k,hm,hn⟩ :=
    ((eventually_cost_potential_eq m f).and (eventually_cost_potential_eq n f)).exists
  rw [hm, hn]
  exact Finset.sum_le_sum fun j _ => monotone_dirichlet_torusPotential (periodFields k f j) hmn

theorem exists_cost_potential_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, 0 < A → ∀ (N : ℕ+) (f : Source N) (n : ℕ),
      cost (potential n f) ≤ C / (A : ℝ) * (∑ x ∈ f.support, ‖f x‖)^2 +
        C * (A : ℝ)^2 * ∑ x ∈ f.support, ‖f x‖^2 := by
  obtain ⟨C,hC,H⟩ := exists_frequencyCost_vector_bound
  refine ⟨C,hC,?_⟩
  intro A hA N f n
  obtain ⟨k,he,hi,hk⟩ := ((eventually_cost_potential_eq n f).and
    ((eventually_injOn_dyadic f.support).and (eventually_ge_atTop (2*A)))).exists
  have hs : 2 * A ≤ isingDyadicSide k :=
    hk.trans ((Nat.le_add_right k 2).trans (Nat.lt_two_pow_self (n := k+2)).le)
  have ht := H A k hA hs N (periodize k f)
  rw [sum_norm_sq_periodize_of_injOn f hi] at ht
  rw [he]
  refine (Finset.sum_le_sum (fun j _ => dirichlet_torusPotential_le n
    (periodFields k f j))).trans (ht.trans ?_)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (sum_norm_periodize_le k f) 2

theorem cost_potential_bddAbove (f : Source N) :
    BddAbove (Set.range fun n => cost (potential n f)) := by
  obtain ⟨C,_,H⟩ := exists_cost_potential_bound
  exact ⟨_, Set.forall_mem_range.mpr (H 1 Nat.one_pos N f)⟩

theorem cost_potential_le (n : ℕ) (f : Source N) : cost (potential n f) ≤ greenForm f :=
  le_ciSup (cost_potential_bddAbove f) n

theorem greenForm_nonneg (f : Source N) : 0 ≤ greenForm f :=
  (cost_nonneg (potential 0 f)).trans (cost_potential_le 0 f)

theorem tendsto_cost_potential (f : Source N) :
    Tendsto (fun n => cost (potential n f)) atTop (𝓝 (greenForm f)) :=
  tendsto_atTop_ciSup (cost_potential_mono f) (cost_potential_bddAbove f)

theorem exists_greenForm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, 0 < A → ∀ (N : ℕ+) (f : Source N),
      greenForm f ≤ C / (A : ℝ) * (∑ x ∈ f.support, ‖f x‖)^2 +
        C * (A : ℝ)^2 * ∑ x ∈ f.support, ‖f x‖^2 := by
  obtain ⟨C,hC,H⟩ := exists_cost_potential_bound
  exact ⟨C,hC,fun A hA N f => ciSup_le (H A hA N f)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
