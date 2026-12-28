module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Direction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Topology.Instances.Real.Lemmas

/-! Choose rational radii independently and correct their product
at just one slot. Together with rational reflections this gives dense
rational configurations whose inverses are rational on the same grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid

open Critical Critical.Interaction Filter
open QFTInfra.Foundation (Point Config)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {n : ℕ} {x : Config 2 n}

def Exact (x : Config 2 n) : Prop :=
  Surface x ∧ (∀ i, Simple (x i)) ∧ (∀ i, Simple (positions x i))

private theorem nearby {p : Point 2} (hp : p ≠ 0) :
    ∃ z : ℕ → Point 2, Tendsto z atTop (𝓝 p) ∧
      ∀ j, Simple (z j) ∧ radius (z j) ∈ scalars ∧ 0 < radius (z j) := by
  have hr := Collision.radius_pos hp
  have hs : radius ((radius p)⁻¹ • p) = 1 :=
    (Stress.Geometry.radius_smul (inv_pos.mpr hr).le _).trans (inv_mul_cancel₀ hr.ne')
  obtain ⟨v, hv, ha⟩ := approximate hs
  obtain ⟨u, _, hu, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto (radius p)
  refine ⟨fun j => (u j : ℝ) • v j, ?_, fun j => ?_⟩
  · simpa only [smul_inv_smul₀ hr.ne'] using ht.smul hv
  have hm : (u j : ℝ) ∈ scalars := SubfieldClass.ratCast_mem _ _
  have hn : 0 < (u j : ℝ) := hr.trans (hu j)
  have he : radius ((u j : ℝ) • v j) = (u j : ℝ) :=
    (Stress.Geometry.radius_smul hn.le _).trans ((congrArg ((u j : ℝ) * ·) (ha j).2).trans (mul_one _))
  exact ⟨(ha j).1.scale hm, he.symm ▸ hm, he.symm ▸ hn⟩

def tune (i : Fin n) (x : Config 2 n) : Config 2 n :=
  fun j => (if j = i then (size x)⁻¹ else (1:ℝ)) • x j

theorem tune_size (i : Fin n) (hx : 0 < size x) : size (tune i x) = 1 := by
  let f (j : Fin n) := if j = i then (size x)⁻¹ else (1:ℝ)
  have h (j) : radius (tune i x j) = f j * radius (x j) :=
    Stress.Geometry.radius_smul (ite_nonneg (inv_pos.mpr hx).le zero_le_one) _
  rw [size]
  simp only [h, Finset.prod_mul_distrib, f, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  exact inv_mul_cancel₀ hx.ne'

theorem dense (hx : Surface x) (i : Fin n) :
    ∃ y : ℕ → Config 2 n, Tendsto y atTop (𝓝 x) ∧ ∀ᶠ j in atTop, Exact (y j) := by
  choose u hu ha using fun k => nearby (hx.away k)
  let z (j : ℕ) (k : Fin n) := u k j
  have hz : Tendsto z atTop (𝓝 x) := tendsto_pi_nhds.mpr hu
  have ht : Tendsto (fun j => size (z j)) atTop (𝓝 1) := by
    rw [← hx.2]
    exact (show Continuous (@size n) by unfold size radius; fun_prop).continuousAt.tendsto.comp hz
  have hm : Tendsto (fun j => tune i (z j)) atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    by_cases hk : k = i
    · simpa only [tune, hk, ite_true, inv_one, one_smul, z] using! (ht.inv₀ one_ne_zero).smul (hu i)
    simpa only [tune, ite_eq_right hk, one_smul, z] using! hu k
  refine ⟨_, hm, ?_⟩
  filter_upwards [hm.eventually ((UniqueCFT.isOpen_distinct_config _).eventually_mem hx.1)] with j hj
  have h₁ : 0 < size (z j) := Finset.prod_pos fun k _ => (ha k j).2.2
  have h₂ : size (z j) ∈ scalars := scalars.prod_mem fun k _ => (ha k j).2.1
  have hs (k) : Simple (tune i (z j) k) := (ha k j).1.scale
    (by split <;> first | exact scalars.inv_mem h₂ | exact scalars.one_mem)
  refine ⟨⟨hj, tune_size i h₁⟩, hs, fun k => ?_⟩
  have h₃ : radius (tune i (z j) k) ^ 2 = square (tune i (z j) k) :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have ht' := (hs k).scale (scalars.inv_mem (hs k).square_mem)
  rw [← h₃] at ht'
  exact ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid
end
