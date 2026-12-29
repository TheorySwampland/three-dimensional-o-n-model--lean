module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Slit.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Seam.Measured
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.InnerMargin
import Mathlib.Tactic.Linarith

/-! Recovery from the slit estimate removes a diameter from the
continuum disk algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Seam

open Filter Set Metric Real MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open Arm.Slot (keep window_keep)
open NonGaussian (betaChi)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {G : Ground H}
  {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot] {t : ℕ → ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)}

omit [TopologicalSpace.SeparableSpace H] [V.NeBot] in
private theorem closure_keep {r R e : ℝ} (hr : 0 < r) (hrr : r < R) (he : 0 < e) :
    closure (keep r e) ⊆ ball 0 R ∩ {z : ℂ | z.re ≠ 0} := by
  have hb : keep r e ⊆ closedBall (0 : ℂ) r :=
    (keep_subset r e).trans ((disk r).subset.trans ball_subset_closedBall)
  have hx : keep r e ⊆ {z : ℂ | e*r ≤ |z.re|} := by
    rintro z (hz | hz)
    · have h : z.re ≤ -(e*r) := hz.2
      exact (show e*r ≤ -z.re by linarith only [h]).trans (neg_le_abs _)
    · exact (show e*r ≤ z.re from hz.2).trans (le_abs_self _)
  have hc : closure (keep r e) ⊆ closedBall (0 : ℂ) r ∩ {z : ℂ | e*r ≤ |z.re|} :=
    closure_minimal (subset_inter hb hx)
      (isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re.abs))
  intro z hz
  obtain ⟨hzB,hzX⟩ := hc hz
  refine ⟨closedBall_subset_ball hrr hzB,fun heq => ?_⟩
  change e*r ≤ |z.re| at hzX
  rw [heq,abs_zero] at hzX
  exact (mul_pos he hr).not_ge hzX

theorem diameter (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (hpair : Pairs G.vacuum (planeNet G.net) t V) (hen : Enlargement G.vacuum (planeNet G.net) t V)
    (R : ℝ) (hR : 0 < R) :
    planeNet G.net (ball 0 R) = planeNet G.net (ball 0 R ∩ {z : ℂ | z.re ≠ 0}) := by
  let X := ball (0 : ℂ) (8*R) ∩ {z : ℂ | 4*R < ‖z‖}
  have hp : IsOpen (ball (0 : ℂ) R ∩ {z : ℂ | z.re ≠ 0}) :=
    isOpen_ball.inter (isClosed_eq Complex.continuous_re continuous_const).isOpen_compl
  have hP : (ball (0 : ℂ) R ∩ {z : ℂ | z.re ≠ 0}).Nonempty := by
    refine ⟨((R/2:ℝ):ℂ),?_⟩
    constructor
    · rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hR)]
      exact half_lt_self hR
    · exact (half_pos hR).ne'
  have hx : IsOpen X := isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  have hX : Sweep.Window X := ⟨hx.measurableSet,isBounded_ball.subset inter_subset_left⟩
  have hn : X.Nonempty := by
    refine ⟨((6*R:ℝ):ℂ),?_⟩
    have hpos : 0 < 6*R := mul_pos (by norm_num) hR
    have hnorm : ‖((6*R:ℝ):ℂ)‖ = 6*R := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
    constructor
    · rw [mem_ball,dist_zero_right,hnorm]
      linarith only [hR]
    · change 4*R < ‖((6*R:ℝ):ℂ)‖
      rw [hnorm]
      linarith only [hR]
  have hAway : closure X ⊆ {z : ℂ | 4*R ≤ ‖z‖} :=
    closure_minimal (fun z hz => (show 4*R < ‖z‖ from hz.2).le)
      (isClosed_le continuous_const continuous_norm)
  have hd : Disjoint (closure X) (closure (ball (0:ℂ) R)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hlo : 4*R ≤ ‖z‖ := hAway hz
    have hhi := mem_closedBall.mp (closure_ball_subset_closedBall hz')
    rw [dist_zero_right] at hhi
    linarith only [hR,hlo,hhi]
  refine measured ht hV hΩ hm hpair hen isOpen_ball (window_ball 0 R) hp hP inter_subset_left
     hx hX hn hd ?_
  intro B Y _ hB _ hY hYX ε hε
  have hB' : closure B ⊆ ball 0 (exp (log R)) := by rwa [exp_log hR]
  obtain ⟨s,hs,hBs⟩ := Contact.disk_compact_radius hB'
  rw [exp_log hR] at hs
  let r := max s (R/2)
  have hr : 0 < r := (half_pos hR).trans_le (le_max_right _ _)
  have hrR : r < R := max_lt hs (half_lt_self hR)
  have hBr : B ⊆ ball 0 r := subset_closure.trans (hBs.trans (ball_subset_ball (le_max_left _ _)))
  have hFar : Disjoint Y (ball (0:ℂ) (4*r)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hlo : 4*R < ‖z‖ := (hYX (subset_closure hz)).2
    have hhi := mem_ball.mp hz'
    rw [dist_zero_right] at hhi
    linarith only [hrR,hlo,hhi]
  obtain ⟨e,he,_,ω,hω,hReading⟩ := sample hν ht hr hε hY hFar
  exact ⟨ball 0 r,keep r e,isOpen_ball,hBr,ball_subset_ball hrR.le,window_keep r e,
    closure_keep hr hrR he,ω,hω,hReading⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Seam
end
