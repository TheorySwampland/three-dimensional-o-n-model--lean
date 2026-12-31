module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Heat.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The vacuum norm of the envelope is linear in the elapsed
time. The signed change is the difference of two positive
windows with that same order of exponential moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Heat

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology
open Collision (Window)
open Sphere.Probe (smul_window)
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Annulus renaming move → shiftField
open MirrorCap.Mean (shifted shifted_window)
open MirrorCap.Shift (tick dimension band band_exhaust budget budget_pos budget_bound negate)

variable {Q : FieldLaw 2} {c Δ A C s σ : ℝ} {F : Point 2 → ℝ} {f g : RealTest}
    (hu : Stress.UnitCovariance (Q.map fun ω => c • ω) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun ω => c • ω))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1)

include hu hr in
theorem tame_signed (hf : HasCompactSupport ⇑f) (hg : Window g) (hσ : 0 < σ)
    (he : ∀ x, |f x| ≤ g x) (hn : ‖reading hu g‖ ≤ σ) :
    Tame Q.toMeasure rate (2*(2*σ)) (reading hu f) := by
  have h₁ : Window (f+g) := ⟨hf.add hg.1,fun x => by
    change 0 ≤ f x + g x
    linarith only [(abs_le.mp (he x)).1]⟩
  have h₂ : energy Δ (f+g : RealTest) ≤ (2*σ)^2 := by
    have hi := (hu 0 0 ((2:ℝ) • g) ((2:ℝ) • g)).1
    simp only [ite_true] at hi
    refine (energy_mono (F := ⇑((2:ℝ) • g)) (fun x => ?_) hi).trans ?_
    · rw [abs_of_nonneg (h₁.2 x)]
      change f x + g x ≤ 2*g x
      linarith only [(abs_le.mp (he x)).2]
    rw [← reading_sq hu,show reading hu ((2:ℝ) • g) = (2:ℝ) • reading hu g from
      map_smul (Stack.readLinear hu) _ _,norm_smul,Real.norm_of_nonneg zero_le_two]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hn zero_le_two) 2
  have h₃ : energy Δ g ≤ (2*σ)^2 := by
    rw [← reading_sq hu]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hn,hσ]) 2
  refine (Tame.add rate_pos (window_tame hu hr (by positivity) h₁ h₂)
    (negate (window_tame hu hr (by positivity) hg h₃))).congr ?_
  filter_upwards [reading_ae hu f] with w hw
  rw [hw,← sub_eq_add_neg,← value_sub,add_sub_cancel_right]

variable {hu} {X : Lp ℝ 2 Q.toMeasure}
    (hv : MeasurePreserving (shiftField (tick s)) Q.toMeasure Q.toMeasure)

include hΔ in
theorem cover_cost (hu : Stress.UnitCovariance (Q.map fun ω => c • ω) Δ)
    (hv : MeasurePreserving (shiftField (tick s)) Q.toMeasure Q.toMeasure)
    (hA : 0 < A) (hC : 0 < C) (hs : s ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ n in atTop, ‖reading hu (cover (3-Δ) A C s n)‖ ≤
      (C*(‖Sphere.half hu‖+1)+A*budget Δ)*s := by
  have hl := (Disk.half_reads hu (dimension hΔ)).limit (dimension hΔ) (Hemisphere.upper (3-Δ)).exhaust
  simp_rw [← Hemisphere.test_eq] at hl
  have hm := (moved _ hv hl).norm
  have hh : ‖Lp.compMeasurePreserving _ hv (Sphere.half hu)‖ = ‖Sphere.half hu‖ :=
    (Lp.compMeasurePreservingₗᵢ ℝ _ hv).norm_map _
  rw [hh] at hm
  obtain ⟨Y,hY⟩ := (band_exhaust Δ s).exists_limit hu (dimension hΔ)
  have hB : DensityReads hu (MirrorCap.Shift.strip (3-Δ) s) Y := ⟨_,_,band_exhaust Δ s,hY⟩
  have hb : ‖Y‖ < budget Δ * s :=
    lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (budget_pos Δ).le hs.1.le)
      ((hB.norm_sq (dimension hΔ)).trans_lt (budget_bound hΔ hs).2)
  filter_upwards [hm.eventually_lt_const (lt_add_one _),hY.norm.eventually_lt_const hb] with n hh₁ hh₂
  change ‖Stack.readLinear hu ((C*s) • shifted (tick s) (Sphere.test (3-Δ) n) + A • MirrorCap.Shift.band (3-Δ) s n)‖ ≤ _
  rw [map_add,map_smul,map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg hC.le hs.1.le),
    Real.norm_of_nonneg hA.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left hh₁.le (mul_nonneg hC.le hs.1.le))
    (mul_le_mul_of_nonneg_left hh₂.le hA.le)).trans_eq (by ring)

include hr hΔ in
theorem change (hA : 0 < A) (hC : 0 < C) (h : Smooth (3-Δ) A C F)
    (hX : DensityReads hu (future.indicator F) X) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ Ioc (0:ℝ) 1,
      MeasurePreserving (shiftField (tick s)) Q.toMeasure Q.toMeasure →
      Tame Q.toMeasure rate (B*s) (fun w => X (shiftField (tick s) w) - X w) := by
  let B := C*(‖Sphere.half hu‖+1)+A*budget Δ
  have hb : 0 < B := by have := budget_pos Δ; unfold B; positivity
  refine ⟨2*(2*B),by positivity,fun s hs hv => ?_⟩
  let Y := Lp.compMeasurePreserving _ hv X
  have he : ⇑(Y-X) =ᵐ[Q.toMeasure] fun w => X (shiftField (tick s) w) - X w := by
    filter_upwards [Lp.coeFn_sub Y X,Lp.coeFn_compMeasurePreserving X hv] with w hw hw'
    exact hw.trans (congrArg (· - X w) hw')
  refine Tame.congr ?_ he
  have hm := moved _ hv (hX.limit (dimension hΔ) h.upper.exhaust)
  have hn := hX.limit (dimension hΔ) (kept_exhaust h hs.1.le)
  refine (Polar.tame_closed _ _).mem_of_tendsto (hm.sub hn) ?_
  filter_upwards [cover_cost hΔ hu hv hA hC hs] with n hn'
  rw [reading_sub,mul_assoc,mul_assoc]
  exact tame_signed hu hr ((shifted_window (tick s) (h.upper.exhaust.window n)).1.sub
    (kept_compact h s n)) (cover_window hA.le hC.le hs.1.le _ n)
    (mul_pos hb hs.1) (cover_le h hs n) hn'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Heat
