module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Definition

/-! A fixed finite family of distinct magnetic points admits a common
positive separation on the rounded lattice tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open scoped Topology

variable {m : ℕ}

def pinnedSites (R : ℕ) (hr : 0 < R) (X : Config 2 m) : Fin m → LatticeBond :=
  fun i => (Collision.cell (reciprocal R hr) (X i),0)

theorem spaced {u : ℕ → ℕ} {X : Config 2 m} (hs : StrictMono u) (hu : ∀ i, 0 < u i)
    (hi : Function.Injective X) (hx : ∀ i, ‖X i‖ < 1) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ᶠ i in atTop, Spaced (u i) d (pinnedSites (u i) (hu i) X) := by
  have hp : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → d < ‖X i - X j‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => (h hij).elim
    exact ((eventually_lt_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne hij)))).filter_mono
      nhdsWithin_le_nhds).mono
      fun _ hd _ => hd
  obtain ⟨d,h₁,h₂,h₃⟩ := (hp.and (((eventually_lt_nhds
    (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  refine ⟨d,h₃,h₂.le,?_⟩
  unfold Spaced
  rw [eventually_and]
  refine ⟨eventually_all.mpr fun i => rounded_inside hs hu (hx i),
    eventually_all.mpr fun a => eventually_all.mpr fun b => ?_⟩
  by_cases hab : a = b
  · exact .of_forall fun _ h => (h hab).elim
  let r := fun i => reciprocal (u i) (hu i)
  have ht (j : Fin m) : Tendsto (fun i => Stress.position (r i) (Collision.cell (r i) (X j)))
      atTop (𝓝 (X j)) :=
    (tendsto_rounded _).comp (Ratio.tendsto_atBot_of_vanishing (vanishing_reciprocal hs hu))
  have hd : Tendsto (fun i => Stress.position (r i)
      (Collision.cell (r i) (X a) - Collision.cell (r i) (X b)))
      atTop (𝓝 (X a - X b)) := by
    refine ((ht a).sub (ht b)).congr fun i => ?_
    funext j
    simp only [Stress.position,Pi.sub_apply,Int.cast_sub,mul_sub]
  filter_upwards [hd.norm.eventually_const_le (h₁ a b hab)] with i hi' _
  rw [mul_comm,← le_inv_mul_iff₀ (Nat.cast_pos.mpr (hu i))]
  have he : ‖Stress.position (r i) ((pinnedSites _ (hu i) X a).1 - (pinnedSites _ (hu i) X b).1)‖ =
      (u i : ℝ)⁻¹ * ‖(pinnedSites _ (hu i) X a).1 - (pinnedSites _ (hu i) X b).1‖ :=
    norm_sample_site (r i) _
  exact hi'.trans_eq he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest
end
