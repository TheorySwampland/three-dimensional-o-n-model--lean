module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Normalize

/-! The limiting mirror is the norm of the plane vector itself.
In particular the radial vector at unit radius bounds the normalized
lattice mirror with constant one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width

open Filter Set Stress.Fixed StatisticalMechanics MeasureTheory
open NonGaussian (betaChi)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (borel_norm)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (radius_limit time_order)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open scoped Topology

variable {f : ℝ → ℝ} {T : Template f} {t a : ℕ → ℝ} {s : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {u : Filter ℕ} {P : Fiber} {C : Frame P u}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E → H} {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}

/-- Rounding at the two times gives the correct relative scale. -/
theorem terminal_shift (ht : Tendsto t u atTop) (v : ℝ) :
    Tendsto (fun i => (terminal (t i + v) : ℝ) / terminal (t i)) u (𝓝 (Real.exp v)) := by
  have he := Real.tendsto_exp_atTop.comp ht
  have h₀ : Tendsto (fun i => (terminal (t i) : ℝ) / Real.exp (t i)) u (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp he
  have h₁ : Tendsto (fun i => (terminal (t i + v) : ℝ) / Real.exp (t i)) u (𝓝 (Real.exp v)) :=
    ((tendsto_nat_floor_mul_div_atTop (Real.exp_pos v).le).comp he).congr fun i => by
      simp only [Function.comp_apply,terminal,Real.exp_add,mul_comm (Real.exp v)]
  have h := h₁.div h₀ one_ne_zero
  rw [div_one] at h
  exact h.congr fun _ => div_div_div_cancel_right₀ (Real.exp_pos _).ne' _ _

theorem output_le (h : Heats J l p) (s : ℝ) (x : H) : ‖output J l p s x‖ ≤ ‖x‖ := by
  rw [output,(l _).norm_map,J.push_apply,J.act.norm_map]
  exact (h.contract _ zero_le_one _).trans_eq (J.act.norm_map _)

omit [InnerProductSpace ℂ H] in
theorem Normalized.mirror_limit (h : Normalized T t a) (hμ : IsFreeBoundaryState betaChi μ)
    (hu : u ≤ atTop) (hj : ∀ z, ‖j z‖ = ‖z‖) {x : H} (hs : 0 < s)
    (hread : Reading C (terminal ∘ t) j (normalized T t a) s x)
    {q : ℕ → ℕ} (hq : Tendsto (fun i => (q i:ℝ)/terminal (t i)) u (𝓝 s)) :
    Tendsto (fun i => Shell.mirror μ (T.X (t i)) (q i) / a i) u (𝓝 ‖x‖) := by
  have ht := h.top.mono_left hu
  have hn := tendsto_terminal.comp ht
  have h₀ := time_order hn (radius_limit hn (half_pos hs)) hq (half_lt_self hs)
  refine (hread.norm hj hq).congr' ?_
  filter_upwards [ht.eventually T.bounded,ht.eventually (T.localize _ (half_pos hs)),h₀.1]
    with i hi hl hr
  have hb : IsBoundedObservable (normalized T t a i) := hi.smul _
  have hd : DependsOn (normalized T t a i) (box (initial (s/2) (t i)) : Set Site) :=
    fun _ _ he => congrArg ((a i)⁻¹ * ·) (hl he)
  rw [borel_norm hb hd hr.le,free_unique hμ NonGaussian.Threshold.free_at_chi,
    normalized,Shell.mirror_smul,abs_of_pos (inv_pos.mpr (h.positive _)),inv_mul_eq_div]

/-- The unit-plane comparison uses the exact normalization of the table. -/
theorem Normalized.upper_at_unit (h : Normalized T t a) (hμ : IsFreeBoundaryState betaChi μ)
    (hu : u ≤ atTop) (hj : ∀ z, ‖j z‖ = ‖z‖) (hh : Heats J l p) {x : H}
    (hread : Reading C (terminal ∘ t) j (normalized T t a) 1 (output J l p 1 x))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, Shell.mirror μ (T.X (t i)) (terminal (t i)) ≤ (‖x‖ + ε) * a i := by
  have hq := terminal_shift (h.top.mono_left hu) 0
  simp only [add_zero,Real.exp_zero] at hq
  have hv := h.mirror_limit hμ hu hj one_pos hread hq
  filter_upwards [hv.eventually_le_const ((output_le hh 1 x).trans_lt
    (lt_add_of_pos_right _ hε))] with i hi
  exact (div_le_iff₀ (h.positive i)).mp hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width
