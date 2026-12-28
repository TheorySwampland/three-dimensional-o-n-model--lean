module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Colored
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated

/-!
# Truncation at the level of the first moment

The wall prediction is clipped at a multiple of its first moment. The error is
quadratic in the response of one distant source, so its power may exceed one.
The character of the reading is kept.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment

open Critical NonGaussian Filter MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report (wall)
open Stress.Fixed.Construction.Mesh.Grid (centered)
open scoped Topology

variable {t R : ℕ} {C A ε : ℝ} {F : Observable}

theorem clip_prediction (ht : 0 < t) (hr : 8 * t < R) (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4 * t)) (box t) (cubeWall (4 * t)) C)
    (ha : Cost betaChi (box (4 * R) \ box (4 * t)) (box (4 * R) \ box (8 * t))
      (cubeWall (4 * t + 1)) A)
    (hole : HoleBound t R ε)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box t : Set Site)) :
    prediction (F - fun ω => Trim.clip (C * A * prediction F t) (wall R F ω)) R ≤
      C * A * ε * prediction F t := by
  let a := C * A * prediction F t
  let Z := wall R F
  let H := fun ω => Trim.excess a (Z ω)
  have ha' : 0 ≤ a := mul_nonneg (mul_pos hC hA).le (prediction_nonneg F t)
  have hz : IsBoundedObservable Z := hf.gibbsAverage _
  have hl : DependsOn Z (cubeWall R : Set Site) :=
    wall_dependsOn (by omega) hf.1
      (hs.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega))))
  have hy := Trim.bounded_clip ha' hz.1
  have hy' : DependsOn (fun ω => Trim.clip a (Z ω)) (cubeWall R : Set Site) :=
    fun _ _ h => congrArg (Trim.clip a) (hl h)
  have hh : IsBoundedObservable H := Trim.bounded_excess a hz.1
  have he : DependsOn H (cubeWall R : Set Site) := fun _ _ h => congrArg (Trim.excess a) (hl h)
  have hp (ω) : 0 ≤ H ω := by unfold H Trim.excess; split <;> norm_num
  have hu (ω) : H ω ≤ 1 := by unfold H Trim.excess; split <;> norm_num
  have hv := prediction_outer ht hr hC hA hc ha hf hs hh he
  have hv' : (∫ ω, |Z ω| * H ω ∂(freeCube R).toMeasure) ≤
      a * ∫ ω, H ω ∂(outside t R).toMeasure := by
    simp only [abs_of_nonneg (hp _)] at hv
    exact hv
  have hz' : IsBoundedObservable (fun ω => |Z ω|) := by
    obtain ⟨M, hM⟩ := hz.2
    exact ⟨continuous_abs.measurable.comp hz.1, M, fun ω => (abs_abs _).le.trans (hM ω)⟩
  rw [Trim.residual hf hy hy']
  change (∫ ω, |Z ω - Trim.clip a (Z ω)| ∂(freeCube R).toMeasure) ≤ _
  simp only [Trim.clip_error ha']
  rw [integral_sub ((hz'.mul hh).integrable _) ((hh.integrable _).const_mul a),
    integral_const_mul]
  apply sub_le_iff_le_add.mpr
  refine hv'.trans ((mul_le_mul_of_nonneg_left (hole H hh.1 he hp hu) ha').trans_eq ?_)
  unfold a
  ring

variable {σ K p : ℝ} {d r : ℕ}

private theorem ratio_choice (hσ : 0 < σ) (hp : p < 2*σ) (C K A : ℝ) :
    ∃ d : ℕ, 8 ≤ d ∧ 5*K ≤ d ∧ C*(5/(d:ℝ))^σ ≤ 1/4 ∧
      A*A*(8*(C*(5/(d:ℝ))^σ)^2) ≤ (2*((2*d : ℕ) : ℝ)^p)⁻¹ := by
  have hh := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := (tendsto_rpow_atTop hσ).comp hh
  have h₂ := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp hh
  let F := 2 * (2:ℝ)^p * (A*A*(8*(C*(5:ℝ)^σ)^2))
  obtain ⟨d, hd, hd', h₃, h₄⟩ := ((eventually_ge_atTop 8).and
    ((hh.eventually_ge_atTop (5*K)).and
      ((h₁.eventually_ge_atTop (4*C*(5:ℝ)^σ)).and (h₂.eventually_ge_atTop F)))).exists
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨d, hd, hd', ?_, ?_⟩
  · change 4*C*(5:ℝ)^σ ≤ (d : ℝ)^σ at h₃
    rw [Real.div_rpow (by norm_num) hd0.le, ← mul_div_assoc]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h₃]
  · change F ≤ (d : ℝ)^(2*σ-p) at h₄
    rw [Real.rpow_sub hd0, mul_comm (2 : ℝ) σ,
      Real.rpow_mul hd0.le, Real.rpow_two, le_div_iff₀ (by positivity)] at h₄
    unfold F at h₄
    rw [Real.div_rpow (by norm_num) hd0.le, Nat.cast_mul, Nat.cast_ofNat,
      Real.mul_rpow (by norm_num) hd0.le]
    field_simp
    linarith only [h₄]

private theorem wall_response (h : Thin.PowerOne σ C K) (hr : 0 < r)
    (hd : 8 ≤ d) (hd' : 5*K ≤ d) :
    Angle.UniformCross (box (4*(2*d*r))) (box (4*r+1)) (cubeWall (2*d*r))
      (C*(5/(d : ℝ))^σ) := by
  have he : ((5*r : ℕ) : ℝ) / ((d*r : ℕ) : ℝ) = 5 / (d : ℝ) := by
    push_cast
    exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hr.ne')
  rw [← he]
  have hdR : 1 ≤ 2*d*r := (show 1 ≤ 2*d by omega).trans (Nat.le_mul_of_pos_right _ hr)
  refine h (5*r) (d*r) (by omega) ?_ 0 _ _ _ (fun x hx => ?_) (fun x hx => ?_)
  · push_cast
    rw [← mul_assoc, mul_comm K]
    exact mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg _)
  · rw [sub_zero]
    exact mem_box_norm.mp (Critical.Cut.box_subset (by omega) hx)
  · rw [sub_zero]
    refine le_trans ?_ (wall_norm hdR hx)
    exact_mod_cast Nat.mul_le_mul_right r (by omega : d ≤ 2*d)

/-- One truncation for all readings and both characters. -/
theorem colored_step (ht : Current.BoundedTwist) (h : Thin.PowerOne σ C K)
    (hσ : 0 < σ) (hp : p < 2*σ) :
    ∃ b : ℕ, 16 ≤ b ∧ ∃ M : ℝ, 0 < M ∧ ∀ χ : (Fin 2 → Bool) → ℝ, (∀ e, χ e = 1 ∨ χ e = -1) →
      ∀ r : ℕ, 0 < r → ∀ X, IsBoundedObservable X → DependsOn X (box r : Set Site) →
        Colored χ X → ∃ Y : Observable, IsBoundedObservable Y ∧
          DependsOn Y (box (b*r) : Set Site) ∧ Colored χ Y ∧
          (∀ ω, |Y ω| ≤ M * prediction X r) ∧
          prediction (X-Y) (b*r) ≤ (2 * (b : ℝ) ^ p)⁻¹ * prediction X r := by
  obtain ⟨A, hA, ha⟩ := heatedPinning ht
  obtain ⟨d, hd, hd', hsmall, hbound⟩ := ratio_choice hσ hp C K A
  refine ⟨2*d, by omega, A*A, mul_pos hA hA, fun χ hχ r hr X hx hs hc => ?_⟩
  have hgap : 8*r < 2*d*r := Nat.mul_lt_mul_of_pos_right (by omega) hr
  have hu := Hole.hole_of_cross (by omega : 4*r+1 < 2*d*r) (wall_response h hr hd hd') hsmall
  have hv := ha betaChi Threshold.betaChi_pos.le le_rfl r hr
  have ha' : 0 ≤ A * A * prediction X r := mul_nonneg (mul_pos hA hA).le (prediction_nonneg X r)
  have hl : DependsOn (wall (2*d*r) X) (box (2*d*r) : Set Site) :=
    (wall_dependsOn (by omega) hx.1 (hs.mono (Finset.coe_subset.mpr
      (Critical.Cut.box_subset (by omega))))).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  refine ⟨fun ω => Trim.clip (A * A * prediction X r) (wall (2*d*r) X ω),
    Trim.bounded_clip ha' (hx.gibbsAverage _).1, fun _ _ he => congrArg (Trim.clip _) (hl he),
    (hc.update hx.1 _).odd hχ (Trim.clip_neg ha'), fun ω => Trim.clip_bound ha' _, ?_⟩
  exact (clip_prediction hr hgap hA hA hv.1 (hv.2 _ (by omega)) hu hx hs).trans
    (mul_le_mul_of_nonneg_right hbound (prediction_nonneg X r))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment
end
