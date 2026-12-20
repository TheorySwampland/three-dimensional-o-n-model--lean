module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.AffineCovariance
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.CovTest
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.TransversePositive

/-! Linear probes on projected spins become affine probes of the rotor
axis. The half-chord radii in the slope bounds match the two planar
spin factors exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Multi
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {T : Type}

def probe (d : Transverse i j) (u : T) (η : T → Spin N) :=
  ⟪d,(spinProj i j (η u)).val⟫_ℝ

def yy (i : Fin N) (u v : T) (η : T → Spin N) := (η u).val i * (η v).val i

theorem continuous_probe (d : Transverse i j) (u : T) : Continuous (probe d u) :=
  continuous_const.inner (𝕜 := ℝ)
    (continuous_subtypeVal.comp ((continuous_spinProj i j).comp (continuous_apply u)))

theorem continuous_yy (i : Fin N) (u v : T) : Continuous (yy i u v) := by
  have hc (t : T) : Continuous (fun η : T → Spin N => (η t).val i) :=
    (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply t))
  exact (hc u).mul (hc v)

theorem abs_probe_le (d : Transverse i j) (u : T) (η : T → Spin N) :
    |probe d u η| ≤ ‖d‖ :=
  (abs_real_inner_le_norm d _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (disc_norm_le _))

def slope (d : Transverse i j) (c : Chord (Transverse i j)) := c.radius * ⟪d,c.axis⟫_ℝ

theorem abs_slope (d : Transverse i j) (c : Chord (Transverse i j)) :
    |slope d c| ≤ ‖d‖ * c.radius := by
  rw [slope,abs_mul,abs_of_pos c.radius_pos,mul_comm]
  apply mul_le_mul_of_nonneg_right _ c.radius_pos.le
  simpa [c.unit] using abs_real_inner_le_norm d c.axis

theorem probe_along (h : i ≠ j) (c : T → Chord (Transverse i j))
    (d : Transverse i j) (u : T) (ω : T → Rotor) :
    probe d u (alongSpin h c ω) = ⟪d,(c u).base⟫_ℝ + slope d (c u) * axis (ω u) := by
  rw [probe,alongSpin,proj_chordSpin,inner_add_right,real_inner_smul_right,slope]
  ring

theorem yy_along (h : i ≠ j) (c : T → Chord (Transverse i j))
    (u v : T) (ω : T → Rotor) :
    yy i u v (alongSpin h c ω) =
      (c u).radius * (c v).radius * (planeX (ω u) * planeX (ω v)) := by
  rw [yy,alongSpin,alongSpin,← coord_re i j,← coord_re i j,coord_chordSpin,coord_chordSpin,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  unfold planeX
  ring

variable {E : Type} [Fintype T] [Fintype E]

theorem covariance_along (h : i ≠ j) (c : T → Chord (Transverse i j))
    (G : EasyPlane T E) (w : T → Profile) (d e : Transverse i j) (u v : T) :
    G.raw w (fun ω => probe d u (alongSpin h c ω) * probe e v (alongSpin h c ω)) *
      (∫ ω, G.weight ω ∂productLaw w) -
      G.raw w (fun ω => probe d u (alongSpin h c ω)) *
        G.raw w (fun ω => probe e v (alongSpin h c ω)) ≤
      ‖d‖ * ‖e‖ * G.raw w (fun ω => yy i u v (alongSpin h c ω)) *
        (∫ ω, G.weight ω ∂productLaw w) := by
  simp only [probe_along,yy_along]
  rw [G.raw_scale w ((c u).radius * (c v).radius)]
  refine (le_abs_self _).trans <| (G.affine_covariance w _ _ _ _ u v).trans ?_
  have hs := mul_le_mul (abs_slope d (c u)) (abs_slope e (c v))
    (abs_nonneg _) (mul_nonneg (norm_nonneg _) (c u).radius_pos.le)
  apply mul_le_mul_of_nonneg_right _ (G.partition_pos w).le
  refine (mul_le_mul_of_nonneg_right hs (G.planeX_nonneg w u v)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
