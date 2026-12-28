module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.System
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Every radial contraction preserves the allowed rates and weakening parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

open StatisticalMechanics MeasureTheory
open Construction.WallGate

variable {Ω S T : Finset Site} {M : Model Ω S T} {p : Node Ω → ℝ}

theorem rate_nonneg (M : Model Ω S T) : 0 ≤ rate M := by
  intro e
  dsimp only [rate, Model.base]
  split
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg NonGaussian.Threshold.betaChi_pos.le (M.bound _ _).1)
      (M.bound _ _).1

private theorem owner_in (M : Model Ω S T) (i : Fin 2) (x : ↥Ω) (hx : x.val ∈ S ∪ T) :
    (M.owner i x).val ∈ S ∪ T := Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp
      (M.left i x) (M.right i x))

private theorem owner_pair (M : Model Ω S T) (i : Fin 2) (x y : ↥Ω)
    (he : M.owner i x = M.owner i y) (hn : x ≠ y) :
    x.val ∈ S ∪ T ∧ y.val ∈ S ∪ T := by
  by_cases hx : x.val ∈ S ∪ T
  · refine ⟨hx, ?_⟩
    by_contra hy
    have hm := owner_in M i x hx
    rw [he, M.inside i y hy] at hm
    exact hy hm
  · by_cases hy : y.val ∈ S ∪ T
    · have hm := owner_in M i y hy
      rw [← he, M.inside i x hx] at hm
      exact (hx hm).elim
    · rw [M.inside i x hx, M.inside i y hy] at he
      exact (hn he).elim

theorem loopFree (M : Model Ω S T) : (graph M).LoopFree (rate M) := by
  rintro ⟨i,e⟩ he
  have hn : Angle.start Ω e ≠ Angle.stop Ω e := by
    intro h
    have hh : e.val.1 = target e.val := congrArg Subtype.val h
    have hy := congrFun hh e.val.2
    simp [target] at hy
  have hh := owner_pair M i _ _ (congrArg Prod.snd he) hn
  exact ite_eq_left hh

theorem angle_mem (S T : Finset Site) (u : Pattern 2 Ω) (x : Node Ω) :
    angle S T u x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold angle
  split
  · exact ⟨zero_le_one, le_rfl⟩
  have he : ‖(u x.2).val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using (u x.2).property
  refine ⟨abs_nonneg _, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans_eq he

theorem Legal.input (hp : Legal S T p) (u : Pattern 2 Ω) (x : Node Ω) :
    p x * angle S T u x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (hp.bound _).1 (angle_mem _ _ _ _).1,
    (mul_le_of_le_one_right (hp.bound _).1 (angle_mem _ _ _ _).2).trans (hp.bound _).2⟩

theorem legal_one (Ω S T : Finset Site) : Legal S T (fun _ : Node Ω => 1) :=
  ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ _ => rfl⟩

theorem Legal.reduce (hp : Legal S T p) (x : Node Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Legal S T (shrink S T x t p) := by
  constructor
  · intro y
    unfold shrink
    split
    · exact ⟨mul_nonneg ht.1 (hp.bound y).1, (mul_le_of_le_one_right ht.1
        (hp.bound y).2).trans ht.2⟩
    · exact hp.bound y
  · intro y hy i j
    by_cases h : y = x.2
    · subst y
      simp [shrink, hy, hp.same _ hy i j]
    · have hn (k : Fin 2) : (k,y) ≠ x := fun he => h (congrArg Prod.snd he)
      simp [shrink, h, hn, hp.same _ hy i j]

theorem continuous_shrink (S T : Finset Site) (x : Node Ω) (p : Node Ω → ℝ) :
    Continuous fun t => shrink S T x t p := by
  apply continuous_pi
  intro y
  unfold shrink
  split
  · exact continuous_id.mul continuous_const
  · exact continuous_const

theorem continuous_density (S T : Finset Site) (x : Node Ω) :
    Continuous (density S T x) := by
  unfold density
  by_cases hx : x.2.val ∈ S ∪ T
  · simp only [ite_eq_left hx]
    exact continuous_const
  · simp only [ite_eq_right hx]
    exact continuous_id

theorem density_nonneg (S T : Finset Site) (x : Node Ω) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ density S T x t := by
  unfold density
  split <;> first | exact zero_le_one | exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
