module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Split

/-! Join a transverse point of the closed unit ball to a phase. This
map stays continuous where the phase radius vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ+} {i j : Fin N}

def discRadius (u : Disc i j) : ℝ := Real.sqrt (1-‖u.val‖^2)

theorem disc_norm_le (u : Disc i j) : ‖u.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using u.property

theorem discRadius_nonneg (u : Disc i j) : 0 ≤ discRadius u := Real.sqrt_nonneg _

theorem discRadius_sq (u : Disc i j) : discRadius u ^ 2 = 1 - ‖u.val‖^2 :=
  Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (disc_norm_le u)))

theorem discRadius_pos {u : Disc i j} (hu : ‖u.val‖ < 1) : 0 < discRadius u := by
  apply Real.sqrt_pos.mpr
  rw [sub_pos]
  simpa using pow_lt_one₀ (norm_nonneg u.val) hu (by decide : (2 : ℕ) ≠ 0)

theorem continuous_discRadius (i j : Fin N) : Continuous (discRadius (i := i) (j := j)) := by
  unfold discRadius
  fun_prop

def joinSpin (h : i ≠ j) (p : Disc i j × Circle) : Spin N :=
  ⟨assemble i j p.1.val ((discRadius p.1 : ℂ) * p.2.val),by
    rw [Metric.mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      assemble_norm_sq h,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,discRadius_sq]
    ring⟩

theorem continuous_joinSpin (h : i ≠ j) : Continuous (joinSpin h) := by
  apply Continuous.subtype_mk
  apply (continuous_assemble h).comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk _)
  exact (Complex.continuous_ofReal.comp ((continuous_discRadius i j).comp continuous_fst)).mul
    (continuous_subtypeVal.comp continuous_snd)

@[simp] theorem spinProj_joinSpin (h : i ≠ j) (u : Disc i j) (z : Circle) :
    spinProj i j (joinSpin h (u,z)) = u :=
  Subtype.ext (transverse_assemble _ _ _ _)

@[simp] theorem coord_joinSpin (h : i ≠ j) (u : Disc i j) (z : Circle) :
    coord i j (joinSpin h (u,z)) = (discRadius u : ℂ) * (z : ℂ) :=
  planar_assemble h _ _

theorem joinSpin_other (h : i ≠ j) (u : Disc i j) (z : Circle)
    (k : Fin N) (hi : k ≠ i) (hj : k ≠ j) :
    (joinSpin h (u,z)).val k = u.val ⟨k,hi,hj⟩ :=
  assemble_other _ _ _ _ _ hi hj

theorem inner_joinSpin (h : i ≠ j) (u v : Disc i j) (z y : Circle) :
    ⟪(joinSpin h (u,z)).val,(joinSpin h (v,y)).val⟫_ℝ =
      ⟪u.val,v.val⟫_ℝ + discRadius u * discRadius v * (z.val * conj y.val).re := by
  rw [inner_split h,spinProj_joinSpin,spinProj_joinSpin,coord_joinSpin,coord_joinSpin,
    map_mul,Complex.conj_ofReal,mul_mul_mul_comm (discRadius u : ℂ),← Complex.ofReal_mul,
    Complex.re_ofReal_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
