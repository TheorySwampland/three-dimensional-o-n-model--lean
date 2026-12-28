module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Grid

/-!
# A bound on the reflected square of a source and its spectators
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

open ContactGrid (spinWord spinWord_bounded)
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

namespace Outside

variable {m : ℕ} {n : ℕ → ℕ} {c : Part} {Z : Gap.Local c n}
    {G : ScalarStressKernel 2 (Fin 2)} {p : ℝ} {y : Config 2 (m+1)}

open Construction.Transfer
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2)

theorem source_square (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (l : Fin m → Fin 2) :
    SquareBound ν (mesh ∘ n) (Z.source.slots z l) := by
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have hr := Z.source.support_vanishes hn
  refine squareBound_of_wall hν (wall_of_twist hν ht) ha (Z.source.slots_bounded z l) ?_ ?_
  · intro ρ r hρ hp
    filter_upwards [hr.eventually_lt hp hρ] with j hj i
    have hle : Z.source.r j ≤ r j :=
      Nat.cast_le.mp (le_of_mul_le_mul_left hj.le (mesh (n j)).property)
    exact (Z.source.slots_support z l j i).mono
      fun _ hx => mem_box_norm.mpr ((mem_box_norm.mp hx).trans (Nat.cast_le.mpr hle))
  intro ρ r hρ hp i
  cases i using Fin.cases with
  | zero => exact hd.source.bounded_at_radius hn ht hρ hp
  | succ b =>
    obtain ⟨E, hE, he⟩ := spin_of_twist hν hS h ht _ _ _ ha hρ hp
    exact ⟨E, hE, he.mono (fun _ hk => hk (l b))⟩

theorem grid_high (hy : y ∈ domain m) :
    ∀ᶠ k in atTop, ∀ i, level k + 2 * (k : ℤ) ≤ (Normal.axis 2).ht (grid k (remote y) i) := by
  refine eventually_all.mpr fun i => ?_
  have hi := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (grid_limit (remote y)) i) 2
  filter_upwards [eventually_gt_atTop 0, hi.eventually_const_le (remote_high hy i)] with k hk he
  rw [Normal.axis_ht]
  change 8 ≤ (mesh k).val * (grid k (remote y) i 2 : ℝ) at he
  rw [mesh_val hk, ← div_eq_inv_mul, le_div_iff₀ (Nat.cast_pos.mpr hk)] at he
  have hw : 8 * (k : ℤ) ≤ grid k (remote y) i 2 := by exact_mod_cast he
  unfold level
  omega

def far (Z : Gap.Local c n) (z : Spacing → Spacing) (l : Fin m → Fin 2)
    (y : Config 2 (m+1)) (j : ℕ) : Observable :=
  group (Z.source.slots z l j) (grid (n j) (remote y)) Finset.univ

theorem far_bounded (Z : Gap.Local c n) (z : Spacing → Spacing) (l : Fin m → Fin 2)
    (y : Config 2 (m+1)) (j : ℕ) : IsBoundedObservable (far Z z l y j) :=
  group_bounded (Z.source.slots_bounded z l j) _ _

theorem far_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (Z : Gap.Local c n)
    (z : Spacing → Spacing) (l : Fin m → Fin 2) (hn : Tendsto n atTop atTop)
    (hy : y ∈ domain m) :
    ∀ᶠ j in atTop, ∃ U : Set Site, U.Finite ∧ U ⊆ {v | level (n j) ≤ (Normal.axis 2).ht v} ∧
      IsLocalL2 ν.toMeasure U (far Z z l y j) := by
  filter_upwards [hn.eventually (grid_high hy), Z.source.shrinks 1] with j hj hr
  refine ⟨_, finite_support _ _ _, ?_, group_local ν (Z.source.slots_bounded z l j)
    (Z.source.slots_support z l j) _ _⟩
  rintro u hu
  obtain ⟨i, _, v, hv, rfl⟩ := Set.mem_iUnion₂.mp hu
  have hmin := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv 2)).1
  have hmax := hj i
  change level (n j) ≤ (Normal.axis 2).ht (_ + v)
  rw [map_add, Normal.axis_ht 2 v]
  omega

theorem far_bound (hn : Tendsto n atTop atTop) (l : Fin m → Fin 2)
    (hs : SquareBound ν (mesh ∘ n) (Z.source.slots z l)) (hy : y ∈ domain m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ j in atTop,
      reflect (Normal.axis 2) ν.toMeasure (level (n j)) (far Z z l y j) (far Z z l y j) ≤ D := by
  obtain ⟨L, hL, hm, hd⟩ := exists_compact_subset (isOpen_injective_config _) (remote_distinct hy)
  obtain ⟨C, ρ, hC, hρ, he⟩ := exists_enclosed hL (fun _ hx => hd hx)
  obtain ⟨D, hD, hb⟩ := hs (3*C+8) (min ρ (8/8)) (by positivity)
    (lt_min hρ (by norm_num)) Finset.univ
  refine ⟨D, hD, ?_⟩
  filter_upwards [hn.eventually (grid_high hy), hn.eventually_gt_atTop 0,
    ((grid_limit (remote y)).comp hn) (mem_interior_iff_mem_nhds.mp hm), hb] with j hj hn' hmem hb'
  have hu : |(level (n j) : ℝ) * (mesh (n j)).val| ≤ 2*C + 8 := by
    rw [mesh_level hn', abs_of_pos (by norm_num)]
    linarith
  have hl : (8:ℝ)/16 ≤ ((n j : ℤ) : ℝ) * (mesh (n j)).val := by
    rw [mesh_val hn', Int.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn'.ne')]
    norm_num
  have hsep := enclosed_doubled (n := Normal.axis 2) (S := Finset.univ)
    (by norm_num : (0:ℝ)<8) hC (he _ hmem) hu hl (.inl fun i _ => hj i)
  rw [far, reflect_group]
  exact hb' _ (hsep.comp (Fintype.equivFin _).symm.injective) _

end Outside


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
