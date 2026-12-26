module

public import ONModel3D.StatisticalMechanics.Cylinder.Compact.Definition
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Pointwise limits of transverse Fourier phases are characters.
Absolute summability of the oscillator dimensions gives convergence
of the partition at any converging stabilizer argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact

open Filter
open Direction (column north)
open Restriction (H)
open scoped Topology

variable {N : ℕ+} {r : ℕ} {β ρ : ℝ}

variable {α : Type*} {l : Filter α} {L : α → ℕ+} {a : α → Rotor.Field N}
  {x : Rotor.Field N} {h : α → H N} {g : H N}
variable {y : ∀ n, Square (L n)} {τ : Momentum → ℂ}

theorem phase [l.NeBot]
    (hτ : ∀ k, Tendsto (fun n => Fock.translation (y n) k) l (𝓝 (τ k))) :
    τ 0 = 1 ∧ (∀ u v, τ (u+v) = τ u * τ v) ∧ ∀ u, ‖τ u‖ = 1 := by
  refine ⟨tendsto_nhds_unique (hτ 0) ?_, fun u v => tendsto_nhds_unique (hτ (u+v)) ?_,
    fun u => tendsto_nhds_unique (hτ u).norm ?_⟩
  · simp only [Fock.translation_zero]; exact tendsto_const_nhds
  · simp only [Fock.translation_add]; exact (hτ u).mul (hτ v)
  · simp only [Fock.translation_norm]; exact tendsto_const_nhds

theorem partition [l.NeBot] (hr : 0 < r) (hh : Tendsto h l (𝓝 g))
    (hτ : ∀ k, Tendsto (fun n => Fock.translation (y n) k) l (𝓝 (τ k))) :
    Tendsto (fun n => Fock.partition r (Fock.translation (y n)) (h n)) l
      (𝓝 (Fock.partition r τ g)) := by
  obtain ⟨h₀, ha, hn⟩ := phase hτ
  let f (n : α) (m : Occupation) :=
    Fock.weight r (Fock.translation (y n)) m * Fock.character m (h n)
  have he (n : α) : Fock.partition r (Fock.translation (y n)) (h n) = ∑' m, f n m :=
    (Fock.phase_sum hr (Fock.translation_zero _) (Fock.translation_add _)
      (Fock.translation_norm _) (h n)).tsum_eq.symm
  simp_rw [he]
  rw [← (Fock.phase_sum hr h₀ ha hn g).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (Energy.summable N.val hr) ?_
    (Eventually.of_forall fun n m => Fock.phase_bound (Fock.translation_norm (y n)) r m (h n))
  intro m
  exact ((hτ (totalMomentum m)).const_mul _).mul
    (((Fock.continuous_character N m).tendsto g).comp hh)

theorem continuous_factor (N : ℕ+) (ρ : ℝ) (r : ℕ) : Continuous (Local.factor (N := N) ρ r) := by
  unfold Local.factor
  fun_prop

theorem model [l.NeBot] (ρ : ℝ) (hr : 0 < r) (ha : Tendsto a l (𝓝 x))
    (hh : Tendsto h l (𝓝 g))
    (hτ : ∀ k, Tendsto (fun n => Fock.translation (y n) k) l (𝓝 (τ k))) :
    Tendsto (fun n => Local.factor ρ r (a n) * Fock.partition r (Fock.translation (y n)) (h n)) l
      (𝓝 (Local.factor ρ r x * Fock.partition r τ g)) :=
  (((continuous_factor N ρ r).tendsto x).comp ha).mul (partition hr hh hτ)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact
end
