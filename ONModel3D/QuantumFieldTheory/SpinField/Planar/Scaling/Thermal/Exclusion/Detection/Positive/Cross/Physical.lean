module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Scale

/-! At a fixed positive dyadic time, the normalized forward wave is
the physical lift of the terminal ground vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology InnerProductSpace
open Mixing (Resolution)
open Selection.Threshold (Fiber)

variable {ι : Type*} {l : Filter ι} {N u : ι → ℕ} {M d : ℝ}
  {P : Fiber} {C : ℝ → Frame P l} {x : Resolution P} {D : P.E →L[ℝ] P.E}
  {χ : P.Charge} {K : Family N Axial.width}

private theorem scale_eq (m : ℤ) (j : ℕ) (hm : 0 ≤ m+j) (d : ℝ) :
    Axial.width j ^ (-d) = ((2:ℝ)^m)^(-d) * ((2:ℝ)^((m+j).toNat))^d := by
  rw [Axial.width,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
    ← zpow_natCast (2:ℝ) (m+j).toNat,Int.toNat_of_nonneg hm,zpow_add₀ (by norm_num),zpow_natCast,
    Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity),← mul_assoc,
    inv_mul_cancel₀ (by positivity),one_mul]

theorem ground_at (hp : Point P χ l atTop N Axial.width x K M) (D : P.E →L[ℝ] P.E) (m : ℤ) :
    Tendsto (fun j : ℕ => Axial.width j ^ (-P.bottom χ) • D (x.state (m+j).toNat))
      atTop (𝓝 (((2:ℝ)^m)^(-P.bottom χ) • D (P.ground χ))) := by
  have hh : Tendsto (fun j : ℕ => (m+j).toNat) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (n+m.natAbs)] with j hj
    omega
  have ht := ((D.continuous.tendsto _).comp (hp.limit.comp hh)).const_smul
    (((2:ℝ)^m)^(-P.bottom χ))
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop m.natAbs] with j hj
  simp only [comp_apply,map_smul,smul_smul,scale_eq m j (by omega)]

theorem Aligned.physical (h : Aligned C x D K)
    (hp : Point P χ l atTop N Axial.width x K M) (m : ℤ)
    (hu : Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 ((2:ℝ)^m))) :
    Tendsto (fun z : ℕ × ι => dist
      (Axial.width z.1 ^ (-P.bottom χ) • wave (u z.2) (sample K z.1 z.2))
      ((C ((2:ℝ)^m)).lift z.2 (((2:ℝ)^m)^(-P.bottom χ) • D (P.ground χ))))
      (atTop.curry l) (𝓝 0) := by
  let A := C ((2:ℝ)^m)
  let y := ((2:ℝ)^m)^(-P.bottom χ) • D (P.ground χ)
  let v (j : ℕ) := Axial.width j ^ (-P.bottom χ) • D (x.state (m+j).toNat)
  have ht : Tendsto (fun j => ‖v j - y‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (ground_at hp D m)
  refine nested ht ?_
  filter_upwards [h,eventually_ge_atTop (3+m.natAbs)] with j hj hj'
  have hd : Tendsto (fun i => dist (A.lift i (v j)) (A.lift i y)) l (𝓝 ‖v j-y‖) := by
    simp only [dist_eq_norm,← map_sub]
    exact A.norm _
  have ha := (hj m (by omega) u hu).const_mul ‖Axial.width j ^ (-P.bottom χ)‖
  rw [mul_zero] at ha
  apply hd.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) ?_ ha
  intro i
  rw [dist_comm,Real.dist_eq]
  refine (abs_dist_sub_le ..).trans_eq ?_
  simp only [A,v,map_smul,dist_eq_norm,← smul_sub,norm_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
