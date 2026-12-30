module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Chance.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Chance.Small
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a large cube, one panel fixes the large-event cost and the
residual conditional information, uniformly in the thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi boxSum)
open Equator Equator.Window
open Equator.Window.Ramp (Gap Ready ball ratio choose_ratio)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Prior.Sheet (Thin window window_core gap_window cube_mono blank Tame)
open Detect (Coupling Row)
open Detect.Window.Ramp.Shell (Origin)
open Detect.Window.Ramp.Budget.Centered (increment)
open Equator.Prior.Sheet (parts)

theorem chance_large (htw : Current.BoundedTwist) (o : Origin) (Q : ℝ) (hQ : 0 ≤ Q) : ∃ Z K : ℝ, 1 ≤ Z ∧ 0 ≤ K ∧
    ∀ (β : ℝ) (ν : State) [Coupling β], Row β ν → ∀ {R : ℕ} {c : Site} {Λ J P T : Finset Site}
      (σ : SpinConfiguration 2) {N : ℝ}, (R:ℝ) * Thermal.m β ≤ 1 → 0 < R →
      move c (box (20*R)) ⊆ Λ → J ⊆ window c R → Thin J Q → P ⊆ move c (box R) →
      T ⊆ window c R → Disjoint T (move c (box (2*R))) → Z ≤ N → (2*N)^(4*o.d.p) ≤ R →
      ∀ e : Set Window.Ramp.White.Sample,
        let law := Window.Ramp.White.law (volumeLaw β Λ 0 σ) (boxSum ν R)
        (∫ p in e, max (increment β (volumeLaw β Λ 0 σ) (boxSum ν R) (window c R)
          J P T blank p) 0 ∂law) ≤ K * (N * √(law.real e) + N^(-(o.d.α/2))) := by
  obtain ⟨Z₀,hZ₀⟩ := relayed htw o Q hQ
  have hlim : Tendsto (fun x : ℝ => o.d.limit x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop o.d.pos)
  obtain ⟨Z₁,hZ₁⟩ := eventually_atTop.mp (hlim.eventually_le_const zero_lt_one)
  have hC := zero_le_one.trans o.d.constant
  have hD := o.positive.le
  refine ⟨max (max 1 o.d.H) (max Z₀ Z₁),2*o.D + 16 + 96*o.d.C,
    (le_max_left _ _).trans (le_max_left _ _),by positivity,?_⟩
  intro β ν _ hrow R c Λ J P T σ N hmass hR hΛ hJ hT hP hT' hd hN hNR e law
  have hN1 : 1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNH : o.d.H ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN₀ : Z₀ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN₁ : Z₁ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNR' : N ≤ (R:ℝ) := (show N ≤ 2*N by linarith).trans
    ((le_self_pow₀ (by linarith) (by have := o.d.degree; omega)).trans hNR)
  obtain ⟨i,hi,hi'⟩ := choose_ratio (zero_lt_one.trans_le hN1) hNR'
  let M := ratio R i
  have hM1 : 1 ≤ M := hN1.trans hi
  have hM : M^(4*o.d.p) ≤ (R:ℝ) := (pow_le_pow_left₀ (by linarith) hi'.le _).trans hNR
  have h₁ : ball c R 1 = move c (box R) := by simp [ball]
  have h₂ : ball c R 2 = move c (box (2*R)) := by
    unfold ball
    rw [show (2:ℝ) * R = ↑(2*R) by norm_cast, Nat.floor_natCast]
  let g : Gap c R ∅ := ⟨1,2,le_rfl,by norm_num,le_rfl,P,T,by rw [h₁]; exact hP,
    by rw [h₂]; exact hd,by simp,by simp⟩
  have hw : g.width = 1 := by norm_num [Gap.width,g]
  have hready : Ready o.d R g.width M := ⟨hNH.trans hi,
    (pow_le_pow_right₀ hM1 (by omega)).trans hM,by rw [hw]; simpa using hM1⟩
  obtain ⟨rel⟩ := hZ₀ β ν hrow σ hmass hR hΛ hJ hT g hT' hready (hN₀.trans hi) hM
  let μ := volumeLaw β Λ 0 σ
  let X := boxSum ν R
  let V := window c R
  have hν := ((window_region β hR hΛ σ) _ (Subset.refl _)).window
  have hPV : P ⊆ V := gap_window g
  have hW2 : rel.W ⊆ move c (box (2*R)) :=
    rel.inside.trans (g.middle_band.trans (Bridge.band_cover g))
  have hWV := hW2.trans window_core
  have hYV := rel.fits.1.trans hWV
  have hPW : Disjoint P rel.W := g.middle_inner.mono_right rel.inside
  have hPT : Disjoint P T := g.apart
  let h := M^(-(4*o.a.β))
  have hh : 0 < h := Real.rpow_pos_of_pos (by linarith) _
  have hh' : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith [o.a.pos])
  have hh3 : (1/h)^3 ≤ M := by
    have he : (1/h)^3 = M^(12*o.a.β) := by
      unfold h
      rw [Real.rpow_neg (by linarith),one_div,inv_inv,← Real.rpow_mul_natCast (by linarith)]
      congr 1
      push_cast
      ring
    rw [he]
    exact Real.rpow_le_self_of_one_le hM1 (by linarith [o.wide,o.d.small,o.a.pos])
  have ht := tail (X := X) (o.finiteCover β) hD hR hΛ σ (union_subset hJ hPV) hh hh' hW2 rel.away e
  have hn := negative (X := X) hν hJ hPV hWV hYV hPW
  have hr := rest_bound (X := X) hν hJ hPV hT' hYV
  have hMl := hZ₁ M (hN₁.trans hi)
  have hMl' : 0 < o.d.limit M := by
    have := o.d.constant
    unfold Ramp.Rate.limit
    positivity
  obtain ⟨hpi,hp⟩ := positive (X := X) hν hJ hPV hT' hYV hPT hMl' hMl rel.error
  have hbi : Integrable (increment β μ X V J P rel.W blank) law := by
    have := (negative (X := X) (Y := blank) hν hJ hPV hWV (empty_subset _) hPW).finite.neg
    simpa only [Pi.neg_def,neg_neg] using this
  have hs := parts hbi hn.finite hpi hr.finite
    (split_increment (β := β) (ν := μ) (X := X) (U := V) (J := J) (P := P) (T := T) rel.fits.1) e
  have hsq : √(o.d.limit M) ≤ 32*o.d.C * N^(-(o.d.α/2)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hN0 : 0 < N := by linarith
    have he : (32*o.d.C * N^(-(o.d.α/2)))^2 = 1024*o.d.C^2 / N^o.d.α := by
      rw [mul_pow,← Real.rpow_mul_natCast hN0.le,show -(o.d.α/2) * (2:ℕ) = -o.d.α by push_cast; ring,Real.rpow_neg hN0.le]
      ring
    rw [he]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN0 _)
      (Real.rpow_le_rpow hN0.le hi o.d.pos.le)
  have ha : 0 ≤ √(law.real e) := Real.sqrt_nonneg _
  have h₃ : (o.D*(1/h)^3 + 12) * √(law.real e) ≤ (o.D*(2*N) + 12*N) * √(law.real e) :=
    mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (hh3.trans hi'.le) hD)
      (by linarith)) ha
  have h₄ : √(law.real e) ≤ N * √(law.real e) := le_mul_of_one_le_left ha hN1
  have h₅ : 0 ≤ N^(-(o.d.α/2)) := Real.rpow_nonneg (by linarith) _
  have h₆ : 0 ≤ N * √(law.real e) := by positivity
  have hsum := hs.trans (add_le_add (add_le_add (add_le_add ht (hn.event e)) hp) (hr.event e))
  refine hsum.trans ?_
  have hlast : (2*o.D + 16 + 96*o.d.C) * (N * √(law.real e) + N^(-(o.d.α/2))) =
      (o.D*(2*N) + 12*N) * √(law.real e) + 4*(N*√(law.real e)) + 96*o.d.C*(N*√(law.real e)) +
      (2*o.D+16)*N^(-(o.d.α/2)) + 3*(32*o.d.C*N^(-(o.d.α/2))) := by ring
  rw [hlast]
  have h₇ : 0 ≤ 96*o.d.C*(N*√(law.real e)) := by positivity
  have h₈ : 0 ≤ (2*o.D+16)*N^(-(o.d.α/2)) := by positivity
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
