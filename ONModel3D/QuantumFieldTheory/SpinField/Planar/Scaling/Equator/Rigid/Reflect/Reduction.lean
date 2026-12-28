module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Balance

/-! Equivalence of the charge and component tests via compactness
of separated readings. The two tests may use unrelated open patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Stress.Fusion.Charge (signs coefficient)
open FirstZero.Ball (Away Analytic)
open UniqueCFT.Kelvin (positions)
open UniqueCFT.Tube (ordered_nonempty ordered_injective ordered_open)
open scoped Topology

variable {ν : State} {A : ℕ → Kernel 2} {d : ℕ → ℝ}

def Extracts (A : ℕ → Kernel 2) (d : ℕ → ℝ) : Prop :=
  ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
    ∃ K Δ, Along A d (u ∘ k) K Δ ∧ Analytic K

theorem Balanced.matches (h : Balanced A d) (hν : IsFreeBoundaryState betaChi ν)
    (hw : ∀ j, LatticeWord ν (A j)) (hs : Extracts A d) :
    Matches A d := by
  intro n hn _ l
  obtain ⟨x, hx⟩ := ordered_nonempty n
  have hz : Away x := fun i e => (hx i).1.ne' (congrFun e 0)
  refine ⟨x, ordered_injective hx, hz, ?_⟩
  filter_upwards [near hz, (ordered_open n).eventually_mem hx] with y h₀ hy
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨k, hk, _, _, ha, ha'⟩ := hs u hu
  have he := h.real (hu.comp hk) ha ha' hν hw hn l (ordered_injective hy) h₀
  exact ⟨k, (sub_eq_zero.mpr he) ▸ ha.limit l (ordered_injective hy) h₀⟩

theorem Matches.complete (h : Matches A d) (hs : Extracts A d)
    {n : ℕ} (hn : 4 ≤ n) (he : Even n) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) (hz : Away x) :
    Tendsto (fun j => A j n l (positions x) - FirstZero.Ball.weight (d j) x * A j n l x)
      atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨k, hk, _, _, ha, ha'⟩ := hs u hu
  have ht := (h.patch (hu.comp hk) ha hn he l).everywhere (ha' n l) hx hz
  exact ⟨k, (sub_eq_zero.mpr ht) ▸ ha.limit l hx hz⟩

theorem Matches.balanced (h : Matches A d) (hs : Extracts A d) : Balanced A d := by
  intro m hm
  obtain ⟨x, hx⟩ := ordered_nonempty (m+m)
  have hz : Away x := fun i e => (hx i).1.ne' (congrFun e 0)
  refine ⟨x, ordered_injective hx, hz, ?_⟩
  filter_upwards [near hz, (ordered_open _).eventually_mem hx] with y h₀ hy
  have ht (l : Fin (m+m) → Fin 2) := (h.complete hs (by omega) ⟨m, rfl⟩ l
    (ordered_injective hy) h₀).const_mul (coefficient (signs m m) l)
  have hu := tendsto_finsetSum Finset.univ fun l _ => ht l
  simp only [mul_zero, Finset.sum_const_zero] at hu
  refine hu.congr fun j => ?_
  rw [channel, channel, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [mul_sub, mul_left_comm]

theorem balanced_iff (hν : IsFreeBoundaryState betaChi ν)
    (hw : ∀ j, LatticeWord ν (A j)) (hs : Extracts A d) :
    Balanced A d ↔ Matches A d :=
  ⟨fun h => h.matches hν hw hs, fun h => h.balanced hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
end
