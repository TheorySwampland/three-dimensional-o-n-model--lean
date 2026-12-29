module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Round.Reading

/-! The zero-field norm of compact round observations is bounded by the
full source at fixed curvature and by the observation radius uniformly
down to zero curvature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Envelope

open Critical MeasureTheory Real Set
open Critical.Interaction (Scales)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped InnerProductSpace

variable {μ : FieldLaw 2} {c Δ s R L : ℝ}
  (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
  (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))

private theorem valued_sub (f g : RealTest) :
    Probe.valued hu (f-g) = Probe.valued hu f-Probe.valued hu g := by
  apply Lp.ext
  filter_upwards [Probe.valued_ae hu (f-g), Probe.valued_ae hu f, Probe.valued_ae hu g,
    Lp.coeFn_sub (Probe.valued hu f) (Probe.valued hu g)] with ω hfg hf hg hh
  rw [hfg,hh,Pi.sub_apply,hf,hg,componentTest,map_sub,map_sub]
  rfl

include hΔ

private theorem at_one : ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ} (hR : 0 < R),
    ‖Probe.valued hu (roundTest Δ (s := 1) zero_le_one hR)‖ ≤ C := by
  let I := ∫ x, Sphere.envelope Δ x
  refine ⟨sqrt I+1,by positivity,fun {R} hR => ?_⟩
  let f := roundTest Δ (s := 1) zero_le_one hR
  have hf : Probe.Below Δ f :=
    ⟨f.continuous.measurable,fun x => ⟨(roundTest_window Δ zero_le_one hR).2 x,
      (roundTest_le Δ zero_le_one hR x).trans_eq (by rw [Probe.base,one_mul]; rfl)⟩⟩
  have hI : 0 ≤ I := integral_nonneg fun _ => mul_nonneg
    (mul_nonneg (add_nonneg zero_le_one (rpow_nonneg (norm_nonneg _) _)) (weight_pos _ _).le)
    (weight_pos _ _).le
  change ‖Probe.valued hu f‖ ≤ sqrt I + 1
  refine (le_of_sq_le_sq ?_ (sqrt_nonneg I)).trans (le_add_of_nonneg_right zero_le_one)
  rw [← real_inner_self_eq_norm_sq, Probe.valued_inner, sq_sqrt hI]
  exact integral_mono (hf.integrable hf hΔ) (envelope_integrable hΔ)
    fun x => (le_abs_self _).trans (hf.bound hf hΔ.1 x)

omit hΔ in
private theorem norm_rescaled (h : Scales μ Δ) (hs : 0 < s) (hR : 0 < R) :
    ‖Probe.valued hu (roundTest Δ hs.le hR)‖ =
      Probe.size Δ s * ‖Probe.valued hu
        (roundTest Δ zero_le_one (mul_pos (sqrt_pos.mpr hs) hR))‖ := by
  let f := roundTest Δ zero_le_one (mul_pos (sqrt_pos.mpr hs) hR)
  have hp := Probe.stretch_preserving h hs
  let A := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ hp
  have he : Probe.valued hu (roundTest Δ hs.le hR) = Probe.size Δ s • A (Probe.valued hu f) := by
    apply Lp.ext
    have ha : ⇑(A (Probe.valued hu f)) =ᵐ[μ.toMeasure]
        (fun x => (c • x) (componentTest 0 f)) ∘ Probe.stretch Δ hs :=
      (Lp.coeFn_compMeasurePreserving _ hp).trans
        (hp.quasiMeasurePreserving.ae_eq_comp (Probe.valued_ae hu f))
    filter_upwards [Probe.valued_ae hu (roundTest Δ hs.le hR), ha,
      Lp.coeFn_smul (Probe.size Δ s) (A (Probe.valued hu f))] with x hx hax hsx
    rw [hx,hsx,Pi.smul_apply,hax]
    change _ = Probe.size Δ s * (c • Probe.stretch Δ hs x) (componentTest 0 f)
    rw [Probe.stretch_read, Probe.round_rescaled]
  rw [he, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ Probe.size Δ s from rpow_nonneg hs.le _), A.norm_map]

theorem full (h : Scales μ Δ) (_hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s R : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (hR : 0 < R),
      ‖Probe.valued hu (roundTest Δ hs.1.le hR)‖ ≤ C / s^2 := by
  obtain ⟨C,hC,hb⟩ := at_one hu hΔ
  refine ⟨C,hC,fun {s R} hs hR => ?_⟩
  have hsize : Probe.size Δ s ≤ (s^2)⁻¹ := by
    rw [Probe.size, ← rpow_natCast, ← rpow_neg hs.1.le]
    exact rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by linarith only [hΔ.1])
  rw [norm_rescaled hu h hs.1 hR, div_eq_mul_inv, mul_comm C]
  exact mul_le_mul hsize (hb (mul_pos (sqrt_pos.mpr hs.1) hR)) (norm_nonneg _) (by positivity)

theorem local_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {s R L : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hR : 0 < R) (hL : 0 < L),
      1 ≤ L → R ≤ L →
        ‖Probe.valued hu (roundTest Δ hs.1 hL - roundTest Δ hs.1 hR)‖ ≤ C * L^3 := by
  obtain ⟨C,hC,hb⟩ := valued_round hu hΔ
  refine ⟨2*C+1,by positivity,fun {s R L} hs hR hL hL₁ hRL => ?_⟩
  have hpow : L^(3-Δ) ≤ L^3 :=
    (rpow_le_rpow_of_exponent_le hL₁ (sub_le_self (3:ℝ) hΔ.1.le)).trans_eq (rpow_natCast _ 3)
  have hpow' : R^(3-Δ) ≤ L^3 :=
    (rpow_le_rpow hR.le hRL (by linarith only [hΔ.2])).trans hpow
  rw [valued_sub]
  calc
    _ ≤ ‖Probe.valued hu (roundTest Δ hs.1 hL)‖ + ‖Probe.valued hu (roundTest Δ hs.1 hR)‖ :=
      norm_sub_le _ _
    _ ≤ C*L^3 + C*L^3 := add_le_add ((hb hs.1 hL).trans (mul_le_mul_of_nonneg_left hpow hC))
      ((hb hs.1 hR).trans (mul_le_mul_of_nonneg_left hpow' hC))
    _ = (2*C)*L^3 := by rw [← add_mul, two_mul]
    _ ≤ (2*C+1)*L^3 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity)

theorem tail (h : Scales μ Δ) (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s R L : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (hR : 0 < R) (hL : 0 < L),
      ‖Probe.valued hu (roundTest Δ hs.1.le hL - roundTest Δ hs.1.le hR)‖ ≤ C / s^2 := by
  obtain ⟨C,hC,hb⟩ := full hu hΔ h hz
  refine ⟨C+C,add_pos hC hC,fun hs hR hL => ?_⟩
  rw [valued_sub, add_div]
  exact (norm_sub_le _ _).trans (add_le_add (hb hs hL) (hb hs hR))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Envelope
end
