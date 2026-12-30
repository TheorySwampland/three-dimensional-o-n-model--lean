module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Climb
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One exponential budget for the canonical layers of the limit. It
depends on the positivity of the letters, on the range of the subtracted
function and on one moment, but not on the width of the cells. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Filter Function MeasureTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Sensor)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal Topology
local notation "Ω" => SpinConfiguration 2

section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
    {X Y : Hilbert p} {k : ℕ} {a b : ℝ}

omit [Fintype A] [MeasurableSingletonClass A] in
theorem lp_add (hk : 1 ≤ k) (hX : MemLp X k p.toMeasure ∧ lpNorm X k p.toMeasure ≤ a)
    (hY : MemLp Y k p.toMeasure ∧ lpNorm Y k p.toMeasure ≤ b) :
    MemLp (X + Y : Hilbert p) k p.toMeasure ∧ lpNorm (X + Y : Hilbert p) k p.toMeasure ≤ a + b := by
  refine ⟨(hX.1.add hY.1).ae_eq (Lp.coeFn_add X Y).symm,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_add X Y),toReal_eLpNorm]
  exact (lpNorm_add_le hX.1 (by exact_mod_cast hk)).trans (add_le_add hX.2 hY.2)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem lp_neg (hX : MemLp X k p.toMeasure ∧ lpNorm X k p.toMeasure ≤ a) :
    MemLp (-X : Hilbert p) k p.toMeasure ∧ lpNorm (-X : Hilbert p) k p.toMeasure ≤ a := by
  refine ⟨hX.1.neg.ae_eq (Lp.coeFn_neg X).symm,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_neg X),toReal_eLpNorm,lpNorm_neg]
  exact hX.2

theorem lp_localize (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k) (S : Finset Site)
    (hX : MemLp X k p.toMeasure ∧ lpNorm X k p.toMeasure ≤ a) :
    MemLp ((Hilbert.sample p hp).localize S X) k p.toMeasure ∧
      lpNorm ((Hilbert.sample p hp).localize S X) k p.toMeasure ≤ a := by
  have h := Transport.localize_moment hp S X k hk
  refine ⟨h.trans_lt hX.1,le_trans ?_ hX.2⟩
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono hX.1.ne h

omit [Fintype A] [MeasurableSingletonClass A] in
theorem lp_exponent {l : ℕ} (h : k ≤ l) (hX : MemLp X l p.toMeasure ∧ lpNorm X l p.toMeasure ≤ a) :
    MemLp X k p.toMeasure ∧ lpNorm X k p.toMeasure ≤ a := by
  have he : ((k:ℕ):ℝ≥0∞) ≤ l := by exact_mod_cast h
  refine ⟨hX.1.mono_exponent he,le_trans ?_ hX.2⟩
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono hX.1.ne (eLpNorm_le_eLpNorm_of_exponent_le he)

/-- Two projections of a vector near W. -/
theorem lp_step (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k) {S U : Finset Site} {V W : Hilbert p}
    (h : MemLp (V - W : Hilbert p) k p.toMeasure ∧ lpNorm (V - W : Hilbert p) k p.toMeasure ≤ a)
    (hW : MemLp W k p.toMeasure)
    (hb : lpNorm ((Hilbert.sample p hp).localize S W - (Hilbert.sample p hp).localize U W : Hilbert p)
      k p.toMeasure ≤ b) :
    lpNorm ((Hilbert.sample p hp).localize S V - (Hilbert.sample p hp).localize U V : Hilbert p)
      k p.toMeasure ≤ a + a + b := by
  have a₃ : MemLp ((Hilbert.sample p hp).localize S W - (Hilbert.sample p hp).localize U W :
      Hilbert p) k p.toMeasure :=
    ((lp_localize hp hk S ⟨hW,le_rfl⟩).1.sub (lp_localize hp hk U ⟨hW,le_rfl⟩).1).ae_eq
      (Lp.coeFn_sub _ _).symm
  have a₄ := lp_add hk (lp_add hk (lp_localize hp hk S h) (lp_neg (lp_localize hp hk U h))) ⟨a₃,hb⟩
  have he : (Hilbert.sample p hp).localize S (V-W) + -(Hilbert.sample p hp).localize U (V-W) +
      ((Hilbert.sample p hp).localize S W - (Hilbert.sample p hp).localize U W) =
        (Hilbert.sample p hp).localize S V - (Hilbert.sample p hp).localize U V := by
    rw [map_sub,map_sub]
    abel
  rw [he] at a₄
  exact a₄.2

end

theorem budget {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 0 < k → ∀ (K : ℕ) (M : ℝ), 1 ≤ M →
      ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {δ' : ℝ} (h : Reported ν p P κ δ') {J : Ω → ℝ}
        {V : Hilbert p}, δ' ≤ δ → Centered L K (fun _ : Site → A => J) →
        Tendsto (fun R => h.vector (rung P J R)) atTop (𝓝 V) →
        (∀ R : ℕ, 1 ≤ R → (∫ q, |lift (rung P J R) q|^(4*k) ∂joint (reader P) ν) ≤ M) →
        Decays p (2*k) d₀ D₀ (canon h.entries_pos V) := by
  obtain ⟨δ₁,hδ₁,hclimb⟩ := climb hν
  obtain ⟨δ₂,hδ₂,htail⟩ := vector_tail hν
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun κ hκ hκ' k hk K M hM => ?_⟩
  obtain ⟨C₁,hC₁,d₁,hd₁,h₁⟩ := (hclimb κ hκ hκ').2 (2*k) (by omega)
  obtain ⟨C₂,hC₂,c₂,hc₂,h₂⟩ := htail k hk
  let c := min (d₁/4) c₂
  have hc : 0 < c := lt_min (by positivity) hc₂
  let r₀ := 4*K+100
  let Q := C₁ + M
  let D := (2*C₁*exp d₁ + C₂*M)*exp c + 2*Q*exp (c*(r₀+1))
  have hD : 0 < D := by positivity
  have hrate : exp (-(c/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hc])
  have hrate' : 0 < 1-exp (-(c/2)) := sub_pos.mpr hrate
  refine ⟨c/2,by positivity,D*(1-exp (-(c/2)))⁻¹,by positivity,?_⟩
  intro A _ _ _ _ L p P δ' h J V hδ' hJ ht hmom
  have hδ₁' := hδ'.trans (min_le_left _ _)
  have hδ₂' := hδ'.trans (min_le_right _ _)
  have hk₂ : 1 ≤ 2*k := by omega
  have hstage (R : ℕ) (hR : 1 ≤ R) := h₁ h hδ₁' hJ ht R hR
  have hV : MemLp V (2*k : ℕ) p.toMeasure ∧ lpNorm V (2*k : ℕ) p.toMeasure ≤ Q := by
    obtain ⟨a₁,a₂⟩ := h.vector_moment (centered_rung h hJ 1).toLocal (show 0 < 4*k by omega)
    have a₃ : lpNorm (h.vector (rung P J 1)) (4*k : ℕ) p.toMeasure ≤ M := by
      refine (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (show 4*k ≠ 0 by omega)).mp ?_
      exact (a₂.trans (hmom 1 le_rfl)).trans (le_self_pow₀ hM (by omega))
    have a₄ := lp_add hk₂ (hstage 1 le_rfl) (lp_exponent (show 2*k ≤ 4*k by omega) ⟨a₁,a₃⟩)
    rw [sub_add_cancel] at a₄
    refine ⟨a₄.1,a₄.2.trans (add_le_add ?_ le_rfl)⟩
    exact mul_le_of_le_one_right hC₁.le (Real.exp_le_one_iff.mpr (by
      push_cast
      linarith only [hd₁]))
  have hl (n : ℕ) := lp_localize h.entries_pos hk₂ (box n) hV
  refine canon_decays h.entries_pos V hc ?_ fun r => ?_
  · refine (hl 0).2.trans ?_
    have h₃ : 1 ≤ exp (c*(r₀+1)) := Real.one_le_exp (by positivity)
    have h₄ : 0 ≤ (2*C₁*exp d₁ + C₂*M)*exp c := by positivity
    have h₅ : Q ≤ 2*Q*exp (c*(r₀+1)) := by
      have : 0 ≤ Q := by positivity
      nlinarith only [h₃,this]
    unfold D
    linarith only [h₄,h₅]
  by_cases hr : r₀ ≤ r
  · let R := r/4
    have hR : 1 ≤ R := by omega
    have a₁ := hstage R hR
    have a₂ := h₂ h hδ₂' (centered_rung h hJ R) hM (hmom R hR) (show 2*(R+1+K)+32 ≤ r by omega)
      (Nat.le_succ r)
    have hW := (h.vector_moment (centered_rung h hJ R).toLocal (show 0 < 2*k by omega)).1
    refine (lp_step h.entries_pos hk₂ a₁ hW a₂).trans ?_
    have h₃ : exp (-(d₁*R)) ≤ exp d₁*exp (-(c*r)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h₄ : (r:ℝ) ≤ 4*R+4 := by exact_mod_cast (show r ≤ 4*R+4 by omega)
      have h₅ : c ≤ d₁/4 := min_le_left _ _
      have h₆ := mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α := ℝ) r)
      nlinarith only [h₄,h₆,hd₁]
    have h₄ : exp (-(c₂*r)) ≤ exp (-(c*r)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right (min_le_right (d₁/4) c₂) (Nat.cast_nonneg (α := ℝ) r)
      linarith only [this]
    have h₅ : exp (-(c*r)) = exp c*exp (-(c*(r+1 : ℕ))) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    calc
      _ ≤ C₁*(exp d₁*exp (-(c*r))) + C₁*(exp d₁*exp (-(c*r))) + C₂*M*exp (-(c*r)) := by gcongr
      _ = (2*C₁*exp d₁ + C₂*M)*exp c*exp (-(c*(r+1 : ℕ))) := by
        rw [h₅]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le
  · have a₁ := (lp_add hk₂ (hl (r+1)) (lp_neg (hl r))).2
    rw [← sub_eq_add_neg] at a₁
    refine le_trans a₁ ?_
    have h₃ : 1 ≤ exp (c*(r₀+1))*exp (-(c*(r+1 : ℕ))) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h₄ : (r:ℝ) ≤ r₀ := by exact_mod_cast (not_le.mp hr).le
      push_cast at h₄ ⊢
      nlinarith only [h₄,hc]
    have h₅ : 0 ≤ (2*C₁*exp d₁ + C₂*M)*exp c*exp (-(c*(r+1 : ℕ))) := by positivity
    have h₆ : 0 ≤ Q := by positivity
    calc
      Q+Q ≤ 2*Q*(exp (c*(r₀+1))*exp (-(c*(r+1 : ℕ)))) := by nlinarith only [h₃,h₆]
      _ ≤ _ := by
        unfold D
        linarith only [h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
