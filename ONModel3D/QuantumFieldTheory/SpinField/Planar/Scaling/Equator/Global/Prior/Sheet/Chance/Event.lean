module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Trial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The positive information density on an event of small probability.
Large cubes use one panel with a ratio chosen from the probability, small
cubes use the crossing bonds only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi boxSum)
open Window
open Window.Ramp (Gap Ready ball ratio choose_ratio)
open Window.Ramp.Shell (Origin)
open Window.Ramp.Budget.Centered (increment)
open Window.Ramp.Budget.Plan.Scale (State)

variable {ν : State} {Q : ℝ}

private theorem parts {μ : Measure Window.Ramp.White.Sample} [IsProbabilityMeasure μ]
    {a b c d f : Window.Ramp.White.Sample → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ) (h : ∀ p, f p = a p + b p + c p + d p)
    (e : Set Window.Ramp.White.Sample) :
    (∫ p in e, max (f p) 0 ∂μ) ≤ (∫ p in e, max (a p) 0 ∂μ) + (∫ p in e, max (b p) 0 ∂μ) +
      (∫ p, max (c p) 0 ∂μ) + ∫ p in e, max (d p) 0 ∂μ := by
  have ha' : Integrable (fun p => max (a p) 0) μ := ha.sup (integrable_const (0:ℝ))
  have hb' : Integrable (fun p => max (b p) 0) μ := hb.sup (integrable_const (0:ℝ))
  have hc' : Integrable (fun p => max (c p) 0) μ := hc.sup (integrable_const (0:ℝ))
  have hd' : Integrable (fun p => max (d p) 0) μ := hd.sup (integrable_const (0:ℝ))
  have h₁ : Integrable (fun p => max (a p) 0 + max (b p) 0) μ := ha'.add hb'
  have h₂ : Integrable (fun p => max (a p) 0 + max (b p) 0 + max (c p) 0) μ := h₁.add hc'
  have h₃ : Integrable (fun p => max (a p) 0 + max (b p) 0 + max (c p) 0 + max (d p) 0) μ :=
    h₂.add hd'
  have hf : Integrable (fun p => max (f p) 0) μ := by
    rw [funext h]
    exact (((ha.add hb).add hc).add hd).sup (integrable_const (0:ℝ))
  have hh := integral_mono (μ := μ.restrict e) hf.restrict h₃.restrict (fun p => by
    dsimp only
    rw [h]
    have h₁ := le_max_left (a p) 0
    have h₂ := le_max_left (b p) 0
    have h₃ := le_max_left (c p) 0
    have h₄ := le_max_left (d p) 0
    exact max_le (by linarith) (by positivity))
  refine hh.trans ?_
  rw [integral_add h₂.restrict hd'.restrict,integral_add h₁.restrict hc'.restrict,
    integral_add ha'.restrict hb'.restrict]
  have := setIntegral_le_integral (s := e) hc' (ae_of_all _ fun p => le_max_right (c p) 0)
  linarith

theorem chance_large (o : Origin ν) (Q : ℝ) (hQ : 0 ≤ Q) : ∃ Z K : ℝ, 1 ≤ Z ∧ 0 ≤ K ∧
    ∀ {R : ℕ} {c : Site} {Λ J P T : Finset Site} (σ : SpinConfiguration 2) {N : ℝ}, 0 < R →
      move c (box (20*R)) ⊆ Λ → J ⊆ window c R → Thin J Q → P ⊆ move c (box R) →
      T ⊆ window c R → Disjoint T (move c (box (2*R))) → Z ≤ N → (2*N)^(4*o.d.p) ≤ R →
      ∀ e : Set Window.Ramp.White.Sample,
        let law := Window.Ramp.White.law (volumeLaw betaChi Λ 0 σ) (boxSum ν R)
        (∫ p in e, max (increment (volumeLaw betaChi Λ 0 σ) (boxSum ν R) (window c R)
          J P T blank p) 0 ∂law) ≤ K * (N * √(law.real e) + N^(-(o.d.α/2))) := by
  obtain ⟨Z₀,hZ₀⟩ := relayed o Q hQ
  have hlim : Tendsto (fun x : ℝ => o.d.limit x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop o.d.pos)
  obtain ⟨Z₁,hZ₁⟩ := eventually_atTop.mp (hlim.eventually_le_const zero_lt_one)
  have hC := zero_le_one.trans o.d.constant
  have hD := o.positive.le
  refine ⟨max (max 1 o.d.H) (max Z₀ Z₁),2*o.D + 16 + 96*o.d.C,
    (le_max_left _ _).trans (le_max_left _ _),by positivity,?_⟩
  intro R c Λ J P T σ N hR hΛ hJ hT hP hT' hd hN hNR e law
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
  obtain ⟨rel⟩ := hZ₀ σ hR hΛ hJ hT g hT' hready (hN₀.trans hi) hM
  let μ := volumeLaw betaChi Λ 0 σ
  let X := boxSum ν R
  let V := window c R
  have hν := ((window_region hR hΛ σ) _ (Subset.refl _)).window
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
  have ht := tail (X := X) o.finiteCover hD hR hΛ σ (union_subset hJ hPV) hh hh' hW2 rel.away e
  have hn := negative (X := X) hν hJ hPV hWV hYV hPW
  have hr := rest_bound (X := X) hν hJ hPV hT' hYV
  have hMl := hZ₁ M (hN₁.trans hi)
  have hMl' : 0 < o.d.limit M := by
    have := o.d.constant
    unfold Ramp.Rate.limit
    positivity
  obtain ⟨hpi,hp⟩ := positive (X := X) hν hJ hPV hT' hYV hPT hMl' hMl rel.error
  have hbi : Integrable (increment μ X V J P rel.W blank) law := by
    have := (negative (X := X) (Y := blank) hν hJ hPV hWV (empty_subset _) hPW).finite.neg
    simpa only [Pi.neg_def,neg_neg] using this
  have hs := parts hbi hn.finite hpi hr.finite
    (split_increment (ν := μ) (X := X) (U := V) (J := J) (P := P) (T := T) rel.fits.1) e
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
