module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Comparison

/-!
# Realizing longitudinal doses as magnetic windows

Each field profile can change with the mesh. Its coefficient is
uniformly bounded in the magnetic window unit, and the annular
two-sided exponential moment is bounded at fixed physical scale.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m r : ℕ} {X : ℕ → Observable}


open Report (size regionAt)

def amplitude (z : Spacing → Spacing) (j : ℕ) (w : Site → ℝ) (x : Site) :=
  w x / Report.scale z j

theorem amplitude_scale (z : Spacing → Spacing) (j : ℕ) (w : Site → ℝ) (x : Site) :
    Report.scale z j * amplitude z j w x = w x :=
  mul_div_cancel₀ _ (Report.scale_pos z j).ne'

theorem profile_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (hv : 0 < v) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ j in atTop, ∀ w, Profile ν C (4 * size v (n j)) w →
      ∀ x, |amplitude z (n j) w x| ≤ D := by
  obtain ⟨L,hL,hl⟩ := Report.unit_bound hν hS h hn hv
  refine ⟨C*L, mul_pos hC hL, ?_⟩
  filter_upwards [hl, (Report.size_grows hn hv).eventually (eventually_gt_atTop 0)]
    with j hj hs w hw x
  have hm := Screen.Approximation.unit_mono hν (show size v (n j) ≤ 4*size v (n j) by omega)
  have he := (inv_anti₀ (Report.unit_pos hν hs) hm).trans hj
  rw [amplitude, abs_div, abs_of_nonneg (hw.1 _), abs_of_pos (Report.scale_pos _ _),
    div_le_iff₀ (Report.scale_pos _ _), mul_assoc]
  exact (hw.2.2 x).trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left he hC.le)

theorem signal_window {s : ℕ} {w : Site → ℝ} (hw : ∀ x ∉ middle (4*s), w x = 0)
    (z : Spacing → Spacing) (j : ℕ) :
    signal (4*s) w = window z (mesh j) 0 (Report.window 128 s) (amplitude z j w) := by
  funext σ
  have he (x) : (mesh j).val ^ 3 * (z (mesh j)).val * amplitude z j w x = w x :=
    amplitude_scale _ _ _ _
  simp only [signal, window, he]
  exact Finset.sum_subset (middle_window s) fun x _ hx => by rw [hw x hx, zero_mul]

theorem signal_power {s : ℕ} {w : Site → ℝ} (hw : ∀ x ∉ middle (4*s), w x = 0)
    (z : Spacing → Spacing) (j r : ℕ) :
    (fun σ => signal (4*s) w σ ^ r) = packet z (mesh j) (fun _ : Fin r => 0)
      (fun _ => Report.window 128 s) (fun _ => amplitude z j w) := by
  funext σ
  simp only [signal_window hw z j, packet, Fin.prod_const]

theorem profile_exp (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (hv : 0 < v) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, ∀ w, Profile ν C (4 * size v (n j)) w →
      (∫ σ, Real.exp (2 * |signal (4 * size v (n j)) w σ|)
        ∂(localLaw (size v (n j))).toMeasure) ≤ B := by
  obtain ⟨D,hD,hd⟩ := profile_bound hν hS h hn hv hC
  obtain ⟨B,hB,hb⟩ := Report.region_form hν hS h hn hv 128 hD
  refine ⟨2 * Real.exp (2^2 * B), by positivity, ?_⟩
  filter_upwards [hd,hb] with j hu hh w hw
  have hs := hh (amplitude z (n j) w) (hu w hw)
  simp only [amplitude_scale, abs_of_nonneg (hw.1 _)] at hs
  have hp := (Mesh.input_of_free hν).pressure.exp_weight_le hw.1 hB.le hs 0 2
  have hq := exp_abs_signal_le hν (4 * size v (n j)) hw.1
  rw [volume_eq] at hq
  refine hq.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [signal_window hw.2.1 z (n j)]
  simp only [window, show ∀ x, (mesh (n j)).val ^ 3 * (z (mesh (n j))).val *
    amplitude z (n j) w x = w x from fun x => amplitude_scale _ _ _ x]
  simpa only [weightedSpin_apply, regionAt] using! hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
