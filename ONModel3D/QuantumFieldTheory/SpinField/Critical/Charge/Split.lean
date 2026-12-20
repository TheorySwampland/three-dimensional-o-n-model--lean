module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Disc

/-! Splitting off the chosen two-dimensional coordinate plane by a real
linear isometry. The corresponding map on ordinary products preserves
Lebesgue measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory

variable {N : ℕ+} {i j : Fin N}

def planar (i j : Fin N) (x : SpinSpace N) : ℂ := x i + Complex.I * x j

def assemble (i j : Fin N) (u : Transverse i j) (z : ℂ) : SpinSpace N :=
  WithLp.toLp 2 fun k => if hi : k = i then z.re else
    if hj : k = j then z.im else u ⟨k,hi,hj⟩

@[simp] theorem assemble_first (i j : Fin N) (u : Transverse i j) (z : ℂ) :
    assemble i j u z i = z.re := by simp [assemble]

theorem assemble_second (h : i ≠ j) (u : Transverse i j) (z : ℂ) :
    assemble i j u z j = z.im := by simp [assemble,h.symm]

theorem assemble_other (i j : Fin N) (u : Transverse i j) (z : ℂ) (k : Fin N)
    (hi : k ≠ i) (hj : k ≠ j) : assemble i j u z k = u ⟨k,hi,hj⟩ := by
  simp [assemble,hi,hj]

@[simp] theorem transverse_assemble (i j : Fin N) (u : Transverse i j) (z : ℂ) :
    transverse i j (assemble i j u z) = u := by
  ext k
  exact assemble_other i j u z _ k.property.1 k.property.2

theorem planar_assemble (h : i ≠ j) (u : Transverse i j) (z : ℂ) :
    planar i j (assemble i j u z) = z := by
  rw [planar,assemble_first,assemble_second h,mul_comm,Complex.re_add_im]

theorem assemble_transverse_planar (i j : Fin N) (x : SpinSpace N) :
    assemble i j (transverse i j x) (planar i j x) = x := by
  ext k
  by_cases hi : k = i
  · simp [hi,planar]
  by_cases hj : k = j
  · simp [assemble,planar,hj,show j ≠ i by exact hj ▸ hi]
  exact assemble_other _ _ _ _ _ hi hj

theorem planar_norm_sq (h : i ≠ j) (x : SpinSpace N) :
    ‖x‖^2 = ‖transverse i j x‖^2 + ‖planar i j x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,sum_residual h]
  congr 1
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [planar,sq]

def spinSplit (h : i ≠ j) : SpinSpace N ≃ₗᵢ[ℝ] WithLp 2 (Transverse i j × ℂ) where
  toFun x := WithLp.toLp 2 (transverse i j x,planar i j x)
  invFun p := assemble i j p.ofLp.1 p.ofLp.2
  left_inv := assemble_transverse_planar i j
  right_inv p := by
    rw [WithLp.ext_iff]
    simp only [transverse_assemble,planar_assemble h,Prod.mk.eta]
  map_add' x y := by
    rw [← WithLp.toLp_add]
    congr 1
    apply Prod.ext
    · rfl
    · change planar i j (x+y) = planar i j x + planar i j y
      simp [planar]
      ring
  map_smul' c x := by
    rw [← WithLp.toLp_smul]
    congr 1
    apply Prod.ext
    · rfl
    · change planar i j (c • x) = c • planar i j x
      simp [planar,Complex.real_smul]
      ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact (planar_norm_sq h x).symm

theorem assemble_norm_sq (h : i ≠ j) (u : Transverse i j) (z : ℂ) :
    ‖assemble i j u z‖^2 = ‖u‖^2 + ‖z‖^2 := by
  rw [planar_norm_sq h,transverse_assemble,planar_assemble h]

theorem assemble_preserving (h : i ≠ j) :
    MeasurePreserving (fun p : Transverse i j × ℂ => assemble i j p.1 p.2)
      (volume.prod volume) volume :=
  (spinSplit h).symm.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)

theorem continuous_assemble (h : i ≠ j) :
    Continuous (fun p : Transverse i j × ℂ => assemble i j p.1 p.2) :=
  (spinSplit h).symm.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
