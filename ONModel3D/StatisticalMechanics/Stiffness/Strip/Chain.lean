module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Steep
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Mass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The quadrant derivatives of the two coefficients, continuity/balance.md (4). With
the factor of both amplitudes their norm of order 5/4 is at most a constant divided
by the number of sites of the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Span (sway)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {N : ℕ+} {β c d₀ : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L : ℕ}
  {S : Finset Site} {k : Site}

/-- The sites which the coefficients read. -/
def reading (L R : ℕ) : Finset Site := neighborhood (zone L R)

/-- The slope of the smooth step is bounded. -/
theorem exists_step_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0:ℝ) 1)
    (hcd.continuous_deriv le_rfl).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases h0 : t < 0
  · have h1 : Real.smoothTransition =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h0] with s hs
      exact Real.smoothTransition.zero_of_nonpos (Set.mem_Iio.mp hs).le
    rw [h1.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  by_cases h2 : 1 < t
  · have h1 : Real.smoothTransition =ᶠ[nhds t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h2] with s hs
      exact Real.smoothTransition.one_of_one_le (Set.mem_Ioi.mp hs).le
    rw [h1.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  · exact (hM t ⟨not_lt.mp h0, not_lt.mp h2⟩).trans (le_max_left _ _)

/-- A function bounded by a combination of three functions. -/
theorem eLpNorm_le_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y₁ Y₂ Y₃ : Ω → ℝ}
    {a₁ a₂ a₃ y : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (hy : 0 ≤ y)
    (hX : AEStronglyMeasurable X μ)
    (h : ∀ᵐ ω ∂μ, |X ω| ≤ a₁ * |Y₁ ω| + a₂ * |Y₂ ω| + a₃ * |Y₃ ω|)
    (b1 : eLpNorm Y₁ low μ ≤ ENNReal.ofReal y) (b2 : eLpNorm Y₂ low μ ≤ ENNReal.ofReal y)
    (b3 : eLpNorm Y₃ low μ ≤ ENNReal.ofReal y) :
    eLpNorm X low μ ≤ ENNReal.ofReal ((a₁ + a₂ + a₃) * y) := by
  have hl := low_facts.2.2.2
  have key {a : ℝ} (ha : 0 ≤ a) {Y : Ω → ℝ} (hY : eLpNorm Y low μ ≤ ENNReal.ofReal y) :
      eLpNorm (a • fun ω => ‖Y ω‖) low μ ≤ ENNReal.ofReal (a * y) := by
    by_cases hm : AEStronglyMeasurable Y μ
    · rw [eLpNorm_const_smul, eLpNorm_norm _ hm, Real.eNorm_eq_ofReal ha, ENNReal.ofReal_mul ha]
      exact mul_le_mul_right hY _
    · rw [eLpNorm_of_not_aestronglyMeasurable hm] at hY
      exact absurd (hY.trans_lt ENNReal.ofReal_lt_top) (lt_irrefl _)
  have h4 : eLpNorm X low μ ≤ eLpNorm ((a₁ • fun ω => ‖Y₁ ω‖) + (a₂ • fun ω => ‖Y₂ ω‖) +
      (a₃ • fun ω => ‖Y₃ ω‖)) low μ := eLpNorm_mono_ae_real hX h
  refine h4.trans ((eLpNorm_add_le hl).trans ((add_le_add (eLpNorm_add_le hl) le_rfl).trans ?_))
  rw [add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (add_le_add (key h1 b1) (key h2 b2)) (key h3 b3)

theorem Steep.measurable (hpos : Span.IsPositive β E ν) {F D : SpinConfiguration N → ℝ} {b : ℝ}
    (h : Steep E ν S k F D b) : AEStronglyMeasurable (fun η => sway E k η * D η) (shade E ν).toMeasure :=
  (measurable_sway E k).aestronglyMeasurable.mul (aestronglyMeasurable_of_inner hpos h.continuous_deriv)

/-- The chain rule for the gate. -/
theorem exists_gate_steep (hpos : Span.IsPositive β E ν) (hc : 0 < c) (hd : 0 < d₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (S : Finset Site) (k : Site) (A DA W DW : SpinConfiguration N → ℝ) (b : ℝ),
      0 ≤ b → Steep E ν S k A DA b → Steep E ν S k W DW b →
        ∃ D, Steep E ν S k (fun η => gate c d₀ (A η) (W η)) D (M * b) := by
  obtain ⟨M, hM, hMb⟩ := exists_step_bound
  have hcd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hs (t : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    (hcd.differentiable one_ne_zero t).hasDerivAt
  have hs' := hcd.continuous_deriv le_rfl
  have hst (t : ℝ) : |Real.smoothTransition t| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact Real.smoothTransition.le_one t
  refine ⟨M / c + M / d₀ + 0, by positivity, fun S k A DA W DW b hb hA hW => ?_⟩
  let u (η : SpinConfiguration N) := A η / c - 1
  let v (η : SpinConfiguration N) := 2 - W η / d₀
  have hu : ContinuousOn u (Span.inner E (S : Set Site)) := (hA.continuous.div_const c).sub continuousOn_const
  have hv : ContinuousOn v (Span.inner E (S : Set Site)) := continuousOn_const.sub (hW.continuous.div_const d₀)
  let D (η : SpinConfiguration N) : ℝ :=
    deriv Real.smoothTransition (u η) * (DA η / c) * Real.smoothTransition (v η) +
      Real.smoothTransition (u η) * (deriv Real.smoothTransition (v η) * (-(DW η / d₀)))
  have hD : ContinuousOn D (Span.inner E (S : Set Site)) :=
    (((hs'.comp_continuousOn hu).mul (hA.continuous_deriv.div_const c)).mul
      (hcd.continuous.comp_continuousOn hv)).add ((hcd.continuous.comp_continuousOn hu).mul
        ((hs'.comp_continuousOn hv).mul (hW.continuous_deriv.div_const d₀).neg))
  refine ⟨D, (hcd.continuous.comp_continuousOn hu).mul (hcd.continuous.comp_continuousOn hv), hD,
    fun η hη => ?_, ?_⟩
  · have h0 : swirlAt E k 0 η = η := Local.swirlAt_zero E k η
    have h1 := ((hA.deriv η hη).div_const c).sub_const 1
    have h2 := ((hW.deriv η hη).div_const d₀).const_sub 2
    have h3 : HasDerivAt (fun θ => Real.smoothTransition (A (swirlAt E k θ η) / c - 1))
        (deriv Real.smoothTransition (u η) * (DA η / c)) 0 :=
      HasDerivAt.comp (0:ℝ) (h₂ := Real.smoothTransition) (by rw [h0]; exact hs _) h1
    have h4 : HasDerivAt (fun θ => Real.smoothTransition (2 - W (swirlAt E k θ η) / d₀))
        (deriv Real.smoothTransition (v η) * (-(DW η / d₀))) 0 :=
      HasDerivAt.comp (0:ℝ) (h₂ := Real.smoothTransition) (by rw [h0]; exact hs _) h2
    have h5 := h3.mul h4
    simp only [h0] at h5
    exact h5
  · refine eLpNorm_le_three (Y₃ := fun η => sway E k η * DA η) (by positivity) (by positivity) le_rfl hb
      ((measurable_sway E k).aestronglyMeasurable.mul (aestronglyMeasurable_of_inner hpos hD))
        (.of_forall fun η => ?_) hA.norm hW.norm hA.norm
    have h1 : |deriv Real.smoothTransition (u η) * (DA η / c) * Real.smoothTransition (v η)| ≤
        M / c * |DA η| := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hc]
      refine (mul_le_of_le_one_right (by positivity) (hst _)).trans ?_
      refine (mul_le_mul_of_nonneg_right (hMb _) (by positivity)).trans_eq (by ring)
    have h2 : |Real.smoothTransition (u η) * (deriv Real.smoothTransition (v η) * (-(DW η / d₀)))| ≤
        M / d₀ * |DW η| := by
      rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hd]
      refine (mul_le_of_le_one_left (by positivity) (hst _)).trans ?_
      refine (mul_le_mul_of_nonneg_right (hMb _) (by positivity)).trans_eq (by ring)
    rw [abs_mul, abs_mul, abs_mul, zero_mul, add_zero]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2))
      (abs_nonneg _)).trans_eq (by ring)

/-- The derivatives of both coefficients. -/
theorem exists_coefficient_steep (hβ : 0 < β) (hs : Span.HasSpan β E ν n)
    (hdec : Span.HasDecay β E ν E.p) (ht : Retain.HasPowerTail β E ν E.p) (hc : 0 < c) (hd : 0 < d₀)
    (hL : 1 ≤ L) : ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℕ, max 1 (Span.reach n) ≤ R → ∀ g : Site → ℝ,
      (∀ x, |g x| ≤ 1) → ∀ k ∈ reading L R,
        (∃ D, Steep E ν (reading L R) k (lead β E n c d₀ L R) D (B / (R:ℝ) ^ 3)) ∧
          ∃ D, Steep E ν (reading L R) k (offset β E n c d₀ L R g) D (B / (R:ℝ) ^ 3) := by
  have hpos : Span.IsPositive β E ν := hs.positive
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := exists_raised_slope hβ hpos hdec ht
  obtain ⟨C₂, c₂, hc₂, h2⟩ := hs.slope
  obtain ⟨A₁, hA₁, a1⟩ := exists_average_steep hpos hC₁ hc₁
  obtain ⟨A₂, hA₂, a2⟩ := exists_average_steep hpos (le_max_right C₂ 0) hc₂
  obtain ⟨M, hM, hgate⟩ := exists_gate_steep hpos hc hd
  let b := max A₁ A₂
  have hb : 0 ≤ b := hA₁.trans (le_max_left _ _)
  refine ⟨(1 * M + 1 / c + 1 / c) * b + M * b, by positivity, fun R hR g hg k hk => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR2 : Span.reach n ≤ L * R := ((le_max_right _ _).trans hR).trans (Nat.le_mul_of_pos_left R hL)
  have hR0 : (0:ℝ) < (R:ℝ) ^ 3 := by positivity
  let S := reading L R
  have hin (x : Site) (hx : x ∈ box (L * R)) : move x (box (Span.reach n)) ⊆ zone L R := fun y hy => by
    rw [Geometry.mem_move_box] at hy
    rw [zone, Pressure.box_mem_iff]
    rw [Pressure.box_mem_iff] at hx
    intro j
    have h4 := abs_le.mp (hy j)
    have h5 := hx j
    have h6 : (Span.reach n : ℤ) ≤ (L * R : ℕ) := by exact_mod_cast hR2
    push_cast at h4 h5 h6 ⊢
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  have hself (x : Site) (hx : x ∈ box (L * R)) : x ∈ S :=
    subset_neighborhood _ (hin x hx Span.self_mem_window)
  have hle {A : ℝ} (hA : A ≤ b) {F D : SpinConfiguration N → ℝ}
      (h : Steep E ν S k F D (A / (R:ℝ) ^ 3)) : Steep E ν S k F D (b / (R:ℝ) ^ 3) :=
    ⟨h.continuous, h.continuous_deriv, h.deriv, h.norm.trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hA hR0.le))⟩
  -- the raised heights
  have r1 (x : Site) (hx : x ∈ box (L * R)) := h1 (zone L R) k hk x (hself x hx)
  choose! DX hX using r1
  have hmass (w : Site → ℝ) (hw : ∀ x, |w x| ≤ 1) : Steep E ν S k (mass β E L R w)
      (fun η => (∑ x ∈ box (L * R), w x * DX x η) / (R:ℝ) ^ 3) (b / (R:ℝ) ^ 3) :=
    hle (le_max_left _ _) (a1 S k (box (L * R)) R w _ DX hR1 hw fun x hx =>
      ⟨(hX x hx).1, (hX x hx).2.1, (hX x hx).2.2.2.1, (hX x hx).2.2.2.2⟩)
  -- the raised weights
  have r2 (x : Site) (hx : x ∈ box (L * R)) : ∃ D : SpinConfiguration N → ℝ,
      ContinuousOn D (Span.inner E (S : Set Site)) ∧
        (∀ η ∈ Span.inner E (S : Set Site),
          HasDerivAt (fun θ => Span.raisedCost β E n (zone L R) x (swirlAt E k θ η)) (D η) 0) ∧
          ∫⁻ η, ENNReal.ofReal (|sway E k η * D η| ^ (5/4 : ℝ)) ∂(shade E ν).toMeasure ≤
            ENNReal.ofReal (C₂ * Real.exp (-(c₂ * dist x k ^ (1/4 : ℝ)))) := by
    obtain ⟨-, D, -, hD⟩ := h2 (zone L R) x (hin x hx)
    refine ⟨D k, (hD k).1, (hD k).2.1, le_trans (le_of_eq (lintegral_congr fun η => ?_)) (hD k).2.2⟩
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    rfl
  choose! DW hW using r2
  have hload : Steep E ν S k (load β E n L R)
      (fun η => (∑ x ∈ box (L * R), (1 : Site → ℝ) x * DW x η) / (R:ℝ) ^ 3) (b / (R:ℝ) ^ 3) := by
    have h := hle (le_max_right _ _) (a2 S k (box (L * R)) R 1
      (fun x => Span.raisedCost β E n (zone L R) x) DW hR1 (fun x => by simp) fun x hx =>
      ⟨(h2 (zone L R) x (hin x hx)).1, (hW x hx).1, (hW x hx).2.1, (hW x hx).2.2.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))⟩)
    have e : (fun η => (∑ x ∈ box (L * R), (1 : Site → ℝ) x * Span.raisedCost β E n (zone L R) x η) /
        (R:ℝ) ^ 3) = load β E n L R := by
      funext η
      simp only [Pi.one_apply, one_mul]
      rfl
    rwa [e] at h
  have hone := hmass 1 fun x => by simp
  have hb' : 0 ≤ b / (R:ℝ) ^ 3 := div_nonneg hb hR0.le
  obtain ⟨DL, hDL⟩ := hgate S k _ _ _ _ _ hb' hone hload
  have hlead : Steep E ν S k (lead β E n c d₀ L R) DL (M * (b / (R:ℝ) ^ 3)) := hDL
  have hup {x : ℝ} {F D : SpinConfiguration N → ℝ} (hx : x ≤ ((1 * M + 1 / c + 1 / c) * b + M * b) / (R:ℝ) ^ 3)
      (h : Steep E ν S k F D x) :
      Steep E ν S k F D (((1 * M + 1 / c + 1 / c) * b + M * b) / (R:ℝ) ^ 3) :=
    ⟨h.continuous, h.continuous_deriv, h.deriv, h.norm.trans (ENNReal.ofReal_le_ofReal hx)⟩
  refine ⟨⟨DL, hup ?_ hlead⟩, ?_⟩
  · rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hR0.le
  -- the quotient
  let A := mass β E L R 1
  let G := mass β E L R g
  let DA (η : SpinConfiguration N) : ℝ := (∑ x ∈ box (L * R), (1 : Site → ℝ) x * DX x η) / (R:ℝ) ^ 3
  let DG (η : SpinConfiguration N) : ℝ := (∑ x ∈ box (L * R), g x * DX x η) / (R:ℝ) ^ 3
  have hG : Steep E ν S k G DG (b / (R:ℝ) ^ 3) := hmass g hg
  have hA0 (η) (hη : η ∈ Span.inner E (S : Set Site)) : 0 < A η := by
    refine div_pos (Finset.sum_pos (fun x hx => ?_) ⟨0, (Pressure.box_mem_iff _ _).mpr fun j => by
      constructor <;> simp <;> positivity⟩) hR0
    rw [Pi.one_apply, one_mul]
    exact (hX x hx).2.2.1 η hη
  let D (η : SpinConfiguration N) : ℝ := DL η * (G η / A η) +
    lead β E n c d₀ L R η * ((DG η * A η - G η * DA η) / A η ^ 2)
  have hD : ContinuousOn D (Span.inner E (S : Set Site)) :=
    (hlead.continuous_deriv.mul (hG.continuous.div hone.continuous fun η hη => (hA0 η hη).ne')).add
      (hlead.continuous.mul (((hG.continuous_deriv.mul hone.continuous).sub
        (hG.continuous.mul hone.continuous_deriv)).div (hone.continuous.pow 2)
          fun η hη => (pow_pos (hA0 η hη) 2).ne'))
  refine ⟨D, hup (x := (1 * M + 1 / c + 1 / c) * (b / (R:ℝ) ^ 3)) ?_ ⟨hlead.continuous.mul
    (hG.continuous.div hone.continuous fun η hη => (hA0 η hη).ne'), hD, fun η hη => ?_, ?_⟩⟩
  · rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hR0.le
  · have h0 : swirlAt E k 0 η = η := Local.swirlAt_zero E k η
    have h3 := (hG.deriv η hη).fun_div (hone.deriv η hη) (by rw [h0]; exact (hA0 η hη).ne')
    have h4 := (hlead.deriv η hη).fun_mul h3
    simp only [h0] at h4
    exact h4
  · have hstep : eLpNorm (fun η => sway E k η * DL η) low (shade E ν).toMeasure ≤
        ENNReal.ofReal (M * (b / (R:ℝ) ^ 3)) := hlead.norm
    have hMne : eLpNorm (fun η => sway E k η * D η) low (shade E ν).toMeasure ≤
        eLpNorm (fun η => sway E k η * DL η) low (shade E ν).toMeasure +
          ENNReal.ofReal ((1 / c + 1 / c + 0) * (b / (R:ℝ) ^ 3)) := by
      have hm1 : AEStronglyMeasurable (fun η => sway E k η * (DL η * (G η / A η))) (shade E ν).toMeasure :=
        (measurable_sway E k).aestronglyMeasurable.mul (aestronglyMeasurable_of_inner hpos
          (hlead.continuous_deriv.mul (hG.continuous.div hone.continuous fun η hη => (hA0 η hη).ne')))
      have hm2 : AEStronglyMeasurable (fun η => sway E k η * (lead β E n c d₀ L R η *
          ((DG η * A η - G η * DA η) / A η ^ 2))) (shade E ν).toMeasure :=
        (measurable_sway E k).aestronglyMeasurable.mul (aestronglyMeasurable_of_inner hpos
          (hlead.continuous.mul (((hG.continuous_deriv.mul hone.continuous).sub
            (hG.continuous.mul hone.continuous_deriv)).div (hone.continuous.pow 2)
              fun η hη => (pow_pos (hA0 η hη) 2).ne')))
      have e : (fun η => sway E k η * D η) = (fun η => sway E k η * (DL η * (G η / A η))) +
          fun η => sway E k η * (lead β E n c d₀ L R η * ((DG η * A η - G η * DA η) / A η ^ 2)) := by
        funext η
        exact mul_add _ _ _
      have hGA (η) (hη : η ∈ Span.inner E (S : Set Site)) : |G η| ≤ A η := abs_mass_le hβ.le E L R hg η
      rw [e]
      refine (eLpNorm_add_le low_facts.2.2.2).trans (add_le_add ?_ ?_)
      · refine eLpNorm_mono_ae hm1 ?_
        filter_upwards [Span.ae_inner hpos (S : Set Site)] with η hη
        have hA1 := hA0 η hη.1
        simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hA1]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀ (hGA η hη.1) hA1.le)
      · refine eLpNorm_le_three (Y₁ := fun η => sway E k η * DG η) (Y₂ := fun η => sway E k η * DA η)
          (Y₃ := fun η => sway E k η * DA η) (by positivity) (by positivity) le_rfl hb' hm2 ?_
            hG.norm hone.norm hone.norm
        filter_upwards [Span.ae_inner hpos (S : Set Site)] with η hη
        have hA1 := hA0 η hη.1
        have hl := lead_mem β E n c d₀ L R η
        have hq : lead β E n c d₀ L R η / A η ≤ 1 / c := by
          by_cases h : lead β E n c d₀ L R η = 0
          · rw [h, zero_div]
            positivity
          · exact div_le_div₀ zero_le_one hl.2 hc (of_gate_ne_zero hc hd h).1
        have hq0 : 0 ≤ lead β E n c d₀ L R η / A η := div_nonneg hl.1 hA1.le
        have e2 : lead β E n c d₀ L R η * ((DG η * A η - G η * DA η) / A η ^ 2) =
            lead β E n c d₀ L R η / A η * (DG η - G η / A η * DA η) := by
          field_simp
        have h5 : |DG η - G η / A η * DA η| ≤ |DG η| + |DA η| := by
          refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul, abs_div, abs_of_pos hA1]
          exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ (hGA η hη.1) hA1.le)
        rw [e2, abs_mul, abs_mul, abs_of_nonneg hq0, abs_mul, abs_mul, zero_mul, add_zero]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul hq h5 (abs_nonneg _) (by positivity))
          (abs_nonneg _)).trans_eq (by ring)
    refine hMne.trans ((add_le_add hstep le_rfl).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine congrArg ENNReal.ofReal ?_
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
