module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Movement

/-! Orient a remote sink at its largest coordinate. The simultaneous
signed permutation preserves both norms and the four-point reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open MeasureTheory Bridge StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (signedPermutation signedPermutation_isometry
  exists_dist_eq_coord)

def Directed (D : ℕ) (v : Site) : Prop :=
  v 0 = D ∧ ∀ i, 0 ≤ v i ∧ v i ≤ D

theorem abs_coord (x : Site) (i : Fin 3) : |(x i:ℝ)| ≤ ‖x‖ := by
  simpa only [Int.norm_eq_abs] using norm_le_pi_norm x i

theorem orient {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (u v : Site) {D : ℕ} (hd : ‖v‖ = D) :
    ∃ p q : Site, ‖p‖ = ‖u‖ ∧ Directed D q ∧ fourPoint ν 0 0 u v = fourPoint ν 0 0 p q := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord v 0
  rw [dist_zero_right,hd,Pi.zero_apply,Int.cast_zero,sub_zero] at hi
  let π := Equiv.swap 0 i
  let ε := fun j => if v (π j) < 0 then (-1:ℤ) else 1
  let T := signedPermutation π ε
  have he (j) : ε j = 1 ∨ ε j = -1 := by unfold ε; split <;> simp
  have hT (j) : T v j = |v (π j)| := by
    change ε j * v (π j) = _
    unfold ε
    split
    · rename_i h
      rw [abs_of_neg h,neg_one_mul]
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h),one_mul]
  have hz : T 0 = 0 := by ext; simp [T,signedPermutation]
  refine ⟨T u,T v,?_,⟨?_,?_⟩,?_⟩
  · have h := (signedPermutation_isometry π ε he).dist_eq u 0
    simpa only [← show T = signedPermutation π ε from rfl,hz,dist_zero_right] using h
  · rw [hT,show π 0 = i from Equiv.swap_apply_left ..]
    exact_mod_cast hi.symm
  · intro j
    rw [hT]
    have h := abs_coord v (π j)
    rw [hd] at h
    exact ⟨abs_nonneg _,by exact_mod_cast h⟩
  · let f := fun σ : SpinConfiguration 2 =>
      XY.re
        (XY.point (σ 0) *
          XY.point (σ 0) /
          (XY.point (σ u) *
            XY.point (σ v)))
    have hf : Continuous f := by
      unfold f
      apply XY.continuous_re.comp
      fun_prop
    have hr := (Threshold.reflected hν).1.cubic π ε he
    have h := integral_map hr.aemeasurable hf.aestronglyMeasurable
    rw [hr.map_eq] at h
    change fourPoint ν 0 0 u v = fourPoint ν (T 0) (T 0) (T u) (T v) at h
    rwa [hz] at h

variable {i D : ℕ} {y : Site}

theorem Inner.coord (hy : Inner i y) (hd : 64*(2:ℝ)^i ≤ D) (k : Fin 3) :
    64 * |y k| ≤ (D:ℤ) := by
  have h := abs_coord y k
  exact_mod_cast (by linarith only [h,hy.2,hd,abs_nonneg (y k:ℝ)] :
    64 * |(y k:ℝ)| ≤ (D:ℝ))

theorem norm_lower {x : Site} (hx : (D:ℤ) ≤ 8*x 0) : (D:ℝ) ≤ 8*‖x‖ := by
  have ht : (D:ℝ) ≤ 8 * (x 0:ℝ) := by exact_mod_cast hx
  linarith only [ht,le_abs_self (x 0:ℝ),abs_coord x 0]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
