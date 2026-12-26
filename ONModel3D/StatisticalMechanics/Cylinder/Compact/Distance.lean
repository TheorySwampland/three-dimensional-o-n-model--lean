module

public import ONModel3D.StatisticalMechanics.Cylinder.Compact.Tangent

/-! Euclidean coordinates and norm of the limiting first-column
displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact

open Filter
open Direction (column north)
open Restriction (H)
open scoped Topology

variable {N : ℕ+} {r : ℕ} {β ρ : ℝ}

theorem pack_norm (x : Rotor.Field N) :
    ‖Chart.pack (x, 0)‖ = Real.sqrt (∑ i, x i ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Rotor.root_sum,
    Chart.pack_zero, norm_zero, zero_pow two_ne_zero, zero_add]
  congr 1
  rw [Finset.sum_subtype (p := fun i : Fin N => 0 < i) _ (fun _ => Finset.mem_Ioi)]
  exact Finset.sum_congr rfl fun i _ => by rw [Chart.pack_axis, Real.norm_eq_abs, sq_abs]

theorem pack_eq (x : Rotor.Field N) :
    Chart.pack (x, 0) = ∑ i : Rotor.Axis N, x i • EuclideanSpace.single i.val (1:ℝ) := by
  apply PiLp.ext
  intro i
  let f := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) i
  change Chart.pack (x, 0) i = f (∑ j : Rotor.Axis N, x j • EuclideanSpace.single j.val (1:ℝ))
  rw [map_sum]
  have he (j : Rotor.Axis N) : f (x j • EuclideanSpace.single j.val (1:ℝ)) =
      if i = j.val then x j else 0 := by
    simp [f, PiLp.single_apply]
  simp only [he]
  rcases (Fin.zero_le i).eq_or_lt with hi | hi
  · subst i
    rw [Chart.pack_zero]
    exact (Finset.sum_eq_zero fun j _ => ite_eq_right j.property.ne).symm
  let k : Rotor.Axis N := ⟨i, hi⟩
  rw [Chart.pack_axis x 0 k, Finset.sum_eq_single_of_mem k (Finset.mem_univ k), ite_eq_left rfl]
  exact fun j _ hj => ite_eq_right fun e => hj (Subtype.ext e.symm)

variable {α : Type*} {l : Filter α} {L : α → ℕ+} {a : α → Rotor.Field N}
  {x : Rotor.Field N} {h : α → H N} {g : H N}

theorem distance (hL : Tendsto L l Shape.widths) (ha : Tendsto a l (𝓝 x)) (h : α → H N) :
    Tendsto (fun n => Real.sqrt (L n).val *
      dist (column (Rotor.turn (L n) (a n) * (h n).val)) (north N))
      l (𝓝 (Real.sqrt (∑ i, x i ^ 2))) := by
  have ht := (tangent hL ha h).norm
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    pack_norm, ← dist_eq_norm, Subtype.dist_eq] using ht

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact
end
