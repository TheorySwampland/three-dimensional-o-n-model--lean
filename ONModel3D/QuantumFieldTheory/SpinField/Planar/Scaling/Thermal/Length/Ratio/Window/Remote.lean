module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Movement
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Average
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Remote

/-! Move the outer endpoint through three planes and average its
possible destinations. The number of destinations pays for the volume
of the resulting annulus independently of the temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.NearLeg Bridge Bridge.Arm
open NonGaussian.Threshold (boxDensity)
open Return (Active)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection diagonalReflection
  signedPermutation signedPermutation_isometry exists_dist_eq_coord)

theorem orient {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : Active ν) (u v : Site) {D : ℕ} (hd : ‖v‖ = D) :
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
    have hr := hν.regular.reflection.cubic π ε he
    have h := integral_map hr.aemeasurable hf.aestronglyMeasurable
    rw [hr.map_eq] at h
    change fourPoint ν 0 0 u v = fourPoint ν (T 0) (T 0) (T u) (T v) at h
    rwa [hz] at h

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i D : ℕ} {v y : Site} {d : ℤ}

private theorem plane (hν : Active ν)
    (hi : 5 ≤ i) (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ)
    (n : Normal) (k : ℤ) (hl : (Charge.latticeFold n k).Lattice)
    (hk : 0 ≤ k) (hv : k ≤ n.ht v) (hp : (D:ℤ) ≤ 8*(n.mirror k v) 0)
    (hy : (D:ℤ) ≤ 8*(n.mirror k (-y)) 0) :
    fourPoint ν 0 0 v (-y) ≤ fourPoint ν 0 0 (n.mirror k v) (-y) + loss ν ρ i D := by
  have hs : (Charge.latticeFold n k).commonSide 0 (n.mirror k v) := by
    left
    simp only [Charge.latticeFold,map_zero,n.ht_mirror]
    omega
  have ht := move_far hν hi hD hd ρ n k hl hs (norm_lower hp) (norm_lower hy)
  rwa [n.mirror_mirror] at ht

theorem axis_step (hν : Active ν)
    (hi : 5 ≤ i) (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (hy : Inner i y)
    (hv : (D:ℤ) ≤ 2*v 0) (hc : 0 ≤ d) (hs : 32*d ≤ D) :
    fourPoint ν 0 0 v (-y) ≤
      fourPoint ν 0 0 (axisReflection 0 (2*v 0-d) v) (-y) + loss ν ρ i D := by
  have ht := hy.coord hd 0
  have hn := neg_le_abs (y 0)
  rw [← Normal.axis_mirror]
  refine plane hν hi hD hd ρ _ _ (Charge.lattice_axis 0 _) (by omega) ?_ ?_ ?_
  · rw [Normal.axis_ht]; omega
  · simp only [Normal.axis_mirror,axisReflection,Function.update_self]
    omega
  · simp only [Normal.axis_mirror,axisReflection,Function.update_self,Pi.neg_apply]
    omega

theorem diagonal_step (hν : Active ν)
    (hi : 5 ≤ i) (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (hy : Inner i y)
    {j : Fin 3} (hj : 0 ≠ j) (hv : (D:ℤ) ≤ 2*v 0) (hv' : 0 ≤ v j)
    (hc : 0 ≤ d) (hs : 32*d ≤ D) :
    fourPoint ν 0 0 v (-y) ≤
      fourPoint ν 0 0 (diagonalReflection 0 j 1 (v 0+v j-d) v) (-y) + loss ν ρ i D := by
  have ht := hy.coord hd j
  have hn := neg_le_abs (y j)
  rw [← Normal.diag_mirror _ _ hj _ (.inl rfl)]
  refine plane hν hi hD hd ρ _ _ (Charge.lattice_diagonal 0 j hj 1 (.inl rfl) _)
    (by omega) ?_ ?_ ?_
  · rw [Normal.diag_ht,one_mul]; omega
  · simp only [Normal.diag_mirror,diagonalReflection,ite_true,one_mul]
    omega
  · simp only [Normal.diag_mirror,diagonalReflection,ite_true,one_mul,Pi.neg_apply]
    omega

theorem three_steps (hν : Active ν) (hi : 5 ≤ i)
    (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (hy : Inner i y)
    (hv : Directed D v) (z : Offset D) :
    fourPoint ν 0 0 v (-y) ≤ fourPoint ν 0 0 (landing v z) (-y) + 3 * loss ν ρ i D := by
  let a : Site := axisReflection 0 (2*v 0 - (z 0).val) v
  let b : Site := diagonalReflection 0 1 1 (a 0+a 1-(z 1).val) a
  have ha : a 0 = v 0 - (z 0).val := by simp [a,axisReflection]; ring
  have hb : b 0 = a 0 - (z 1).val := by simp [b,diagonalReflection]; ring
  have he : diagonalReflection 0 2 1 (b 0+b 2-(z 2).val) b = landing v z := by
    funext j
    fin_cases j <;> simp [landing,b,a,diagonalReflection,axisReflection] <;> ring
  have h₀ := offset_bound z 0
  have h₁ := offset_bound z 1
  have h₂ := offset_bound z 2
  have hx := hv.1
  have hx₀ := axis_step hν hi hD hd ρ hy (v := v) (by omega)
    (Int.natCast_nonneg _) h₀
  have hx₁ := diagonal_step hν hi hD hd ρ hy (v := a) (j := 1)
    (by decide) (by omega) (by simpa [a,axisReflection] using (hv.2 1).1)
    (Int.natCast_nonneg _) h₁
  have hx₂ := diagonal_step hν hi hD hd ρ hy (v := b) (j := 2)
    (by decide) (by omega) (by simpa [b,a,diagonalReflection,axisReflection] using (hv.2 2).1)
    (Int.natCast_nonneg _) h₂
  rw [he] at hx₂
  change fourPoint ν 0 0 v (-y) ≤ fourPoint ν 0 0 a (-y) + _ at hx₀
  change fourPoint ν 0 0 a (-y) ≤ fourPoint ν 0 0 b (-y) + _ at hx₁
  linarith only [hx₀,hx₁,hx₂]

theorem fourPoint_shift (hν : Active ν) (x y b : Site) :
    fourPoint ν y y x b = visitMoment ν (y-x) (b-x) := by
  let f (σ : SpinConfiguration 2) :=
    XY.re (XY.point (σ (y-x)) ^ 2 / (XY.point (σ 0) * XY.point (σ (b-x))))
  have hf : Continuous f := XY.continuous_re.comp (by fun_prop : Continuous
    (fun σ : SpinConfiguration 2 =>
      XY.point (σ (y-x)) ^ 2 / (XY.point (σ 0) * XY.point (σ (b-x)))))
  have h := integral_translate x ν hf
  rw [(translationInvariant_iff _).mp hν.regular.reflection.stationary x] at h
  simpa only [visitMoment, fourPoint, f, shift, add_zero, add_sub_cancel, sq] using h.symm

variable {u : Site} {m : ℕ} {ρ Z K : ℝ}

theorem endpoint_sum (hν : Active ν) (hi : 5 ≤ i)
    (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (hu : (2:ℝ)^i ≤ ‖u‖)
    (hv : Directed D v) (hy : Inner i y) :
    (Fintype.card (Offset D):ℝ) * (fourPoint ν 0 0 u v - 4 * loss ν ρ i D) ≤
      ∑ b ∈ annulus D, visitMoment ν y b := by
  have ht := move_near hν hi hu hy (norm_lower (x := v) (by rw [hv.1]; omega)) hD ρ
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum_of_injOn (fun z : Offset D => y + landing v z)
    (fun _ _ _ _ h => landing_injective D v (add_left_cancel h)) ?_ ?_ ?_
  · intro b hb
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hb
    exact mem_annulus.mpr (landing_outer hv z hy hd)
  · intro z _
    have he := three_steps hν hi hD hd ρ hy hv z
    rw [fourPoint_comm_right ν 0 0 (landing v z),fourPoint_shift hν (-y) 0 (landing v z),
      zero_sub,neg_neg,sub_neg_eq_add,add_comm (landing v z)] at he
    linarith only [he,ht]
  · intro b _ _
    obtain ⟨β,hb,rfl⟩ := hν
    exact visitMoment_nonneg hb.1.le y b

variable {c : ℝ}

theorem remote_bound (hν : Active ν) (hK : 0 < K)
    (hfirst : ∀ {j : ℕ} {R : Finset Site} {b : Site} {H Y : ℝ},
      R ⊆ box (2^j) → 0 < H → twoPoint ν b ≤ H → 1 ≤ Y → Input ν ρ j b R (Y*H) →
      ∑ x ∈ R, visitMoment ν x b ≤ K * Y^(1/(m:ℝ)) * ((2:ℝ)^j)^3 * width ν ρ j * H)
    (hc : 0 < c) (hi : 5 ≤ i) {S : Finset Site} (hS : c * ((2:ℝ)^i)^3 ≤ S.card)
    (hs : ∀ y ∈ S, Inner i y) (hZ : 1 ≤ Z) (ih : ∀ j < i, Control ν ρ j Z)
    (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) {u v : Site} (hu : (2:ℝ)^i ≤ ‖u‖)
    (hv : Directed D v) :
    fourPoint ν 0 0 u v ≤ (32 * 32^ρ * factor + (160^3*K*factor/c) * Z^(1/(m:ℝ))) *
      boxDensity ν D * width ν ρ i := by
  have hf := factor_pos
  have hx := density_pos hν hD
  have hw := width_pos hν ρ i
  have hz : 0 < Z := zero_lt_one.trans_le hZ
  have hsub : S ⊆ box (2^i) := by
    intro x hx'
    rw [Critical.mem_box_norm,Nat.cast_pow,Nat.cast_two]
    linarith only [(hs x hx').2,norm_nonneg x]
  have ha := Finset.sum_le_sum (s := S) (fun y hy =>
    endpoint_sum hν hi hD hd ρ hu hv (hs y hy))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at ha
  let V := K * Z^(1/(m:ℝ))
  have hb : (S.card:ℝ) * ((Fintype.card (Offset D):ℝ) *
      (fourPoint ν 0 0 u v - 4 * loss ν ρ i D)) ≤
      (annulus D).card * (V * ((2:ℝ)^i)^3 * (width ν ρ i * (factor * boxDensity ν D))) := by
    refine ha.trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun b hb => ?_
    have hbo := mem_annulus.mp hb
    rw [← mul_assoc _ (width ν ρ i)]
    exact hfirst hsub (mul_pos hf hx) (point_near hν hD (by linarith only [hbo.1,norm_nonneg b]))
      hZ (window_input hν hZ ih hd hbo hs)
  have hn : 0 < (Fintype.card (Offset D):ℝ) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    positivity
  refine (NearLeg.cancel_volumes hc (show 0 < V from by unfold V; positivity)
    (by positivity) hn hS (card_annulus D) (by positivity) hb).trans_eq ?_
  unfold V loss
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window
