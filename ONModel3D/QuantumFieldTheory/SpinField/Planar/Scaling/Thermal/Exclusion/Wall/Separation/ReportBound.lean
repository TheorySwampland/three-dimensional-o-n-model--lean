module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.LimitRatio

/-! The truncated report has a bounded remote factor. The full
observation error is paid by one small-denominator threshold and
one event in the remote angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {L B K : Set Site} {U X Y : Reading} {a c t : ℝ} {μ : Measure Spin}

def remoteFactor (L B K : Set Site) (t : ℝ) (U : Reading) :=
  ratio t (predictOld B U) (supply L B K U)

theorem remote_valid (L B K : Set Site) (ht : 0 < t) (hu : Valid U) :
    Valid (remoteFactor L B K t U) :=
  ratio_valid ht (predictOld_valid _ hu) (supply_valid _ _ _ hu)

theorem remote_on (hk : L ∩ B = K) (t : ℝ) (U : Reading) :
    DependsOn (remoteFactor L B K t U) B :=
  ratio_on _ (predictOld_on _ _) ((supply_on hk U).mono (hk.ge.trans Set.inter_subset_right))

private theorem outer_factor {A : Reading} (ha : Valid A) (hx : Valid X) (hy : Valid Y)
    (hb : DependsOn Y B) (K : Set Site) (t c : ℝ) :
    t * (∫ σ, c * A σ * (Y σ * X σ) ∂replaced B K) =
      c * (∫ σ, t * (Y σ * average B K (fun τ => A τ * X τ) σ) ∂vacuum) := by
  have he : (fun σ => c * A σ * (Y σ * X σ)) = fun σ => c * (Y σ * (A σ * X σ)) := by
    funext σ
    ring
  rw [he,integral_const_mul,integral_const_mul,mul_left_comm,
    show replaced B K = resample vacuum B K from rfl,integral_resample _ _ _ (hy.mul (ha.mul hx))]
  simp_rw [average_factor _ _ hb]

theorem report_bound (hk : L ∩ B = K) (h : Subdensity μ c U) (hx : Valid X)
    (ha : 0 < a) (ht : 0 < t) :
    |c * (∫ σ, report L B K U X σ ∂vacuum) -
      t * (∫ σ, c * predictOld L U σ * (remoteFactor L B K t U σ * X σ) ∂replaced B K)| ≤
      a + ∫ σ, above (a*t) c (predictOld B U) σ ∂μ := by
  have hu := h.2.1
  have hv := average_valid B K ((predictOld_valid L hu).mul hx)
  have hw := predictOld_valid B hu
  have hy := remote_valid L B K ht hu
  have hl := below_valid a c (supply_valid L B K hu)
  have hr := above_valid (a*t) c hw
  have hi := ((hw.mul hl).int vacuum)
  have hj := ((hw.mul hr).int vacuum)
  have hb := below_cost hu hk c ha
  have hc := h.marginal hr (above_on _ _ (predictOld_on B U))
  rw [outer_factor (predictOld_valid L hu) hx hy (remote_on hk _ _) K t c,
    ← mul_sub,abs_mul,abs_of_pos h.1]
  refine le_trans ?_ (add_le_add hb hc)
  rw [← mul_add,← integral_add hi hj,← integral_sub ((report_valid L B K hu hx).int vacuum)
    (((hy.mul hv).int vacuum).const_mul t)]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
    (integral_mono (((report_valid L B K hu hx).int vacuum).sub
      (((hy.mul hv).int vacuum).const_mul t)).abs (hi.add hj) ?_)) h.1.le
  exact fun σ => ratio_error a h.1 ht hw (supply_valid L B K hu) σ
    (hv.2 σ).1 (numerator_le _ _ _ hu hx σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
