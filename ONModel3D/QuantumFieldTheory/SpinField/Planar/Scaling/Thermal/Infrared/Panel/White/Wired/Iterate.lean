module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Return
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Absorb the return on a single finite row. All recursion changes the
inner radius while keeping the temperature and outer radius fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open NonGaussian.Qualification (amplitude)
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial

variable {β : Length.Band} {α C K ε : ℝ} {a L s d : ℕ}

private theorem restrict_row {j : ℕ} (h : Power.Row (XY.freeState β) α C d) (hj : j ≤ d) :
    Power.Row (XY.freeState β) α C j :=
  ⟨h.free,h.pos,h.small,h.constant,fun _ hr hrj => h.density _ hr (hrj.trans hj),
    fun _ _ hr hri hij => h.magnetic _ _ hr hri (hij.trans hj),
    fun _ _ hr hri hij => h.gain _ _ hr hri (hij.trans hj),
    fun _ _ hr hri hij => h.harmonic _ _ hr hri (hij.trans hj)⟩

theorem iterate (hw : (d:ℝ)*m β ≤ 1) (h : Power.Row (XY.freeState β) α C d) (ha : 2 ≤ a) (hl : a ≤ L)
    (he : 0 ≤ ε) (he' : ε * (C * (a:ℝ)^2) ≤ 1/2)
    (ht : Step a L K ε) (hs : 1 ≤ s) (hd : s ≤ d) :
    ∀ᶠ N : ℕ in atTop, mass β s d N * amplitude (XY.freeState β) s ≤
      max (C * (L:ℝ)^2) (2*K) * amplitude (XY.freeState β) d := by
  let B := max (C * (L:ℝ)^2) (2*K)
  have hB : 2*K ≤ B := le_max_right _ _
  have hb := h.free.amplitude_pos d
  induction hn : d - s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hr : d ≤ L * s
    · exact Eventually.of_forall fun N => (short h hs hd hr N).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)
    have hm : s < a * s := by
      have := Nat.mul_le_mul_right s ha
      omega
    have hu := (Nat.mul_le_mul_right s hl).trans (lt_of_not_ge hr).le
    have hn' : d - a*s < n := by omega
    have hh := ih _ hn' (hs.trans hm.le) hu rfl
    filter_upwards [ht β s d hs (lt_of_not_ge hr) hw,hh] with N hN hN'
    have h₀ := h.free.amplitude_pos s
    have h₁ := dilation (restrict_row h hu) hs hm.le (le_refl (a*s))
    have hx := mul_le_mul_of_nonneg_left h₁ (mul_nonneg he (mass_nonneg β (a*s) d N))
    have hy := mul_le_mul_of_nonneg_right he' (mul_nonneg (mass_nonneg β (a*s) d N)
      (h.free.amplitude_pos (a*s)).le)
    have hz : ε * mass β (a*s) d N * amplitude (XY.freeState β) s ≤ (1/2) * (B * amplitude (XY.freeState β) d) := by
      change mass β (a*s) d N * amplitude (XY.freeState β) (a*s) ≤ B * amplitude (XY.freeState β) d at hN'
      linarith only [hx,hy,hN']
    have hf := mul_le_mul_of_nonneg_right hN h₀.le
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ h₀.ne'] at hf
    change _ ≤ B * amplitude (XY.freeState β) d
    linarith only [hf,hz,mul_le_mul_of_nonneg_right hB hb.le]


theorem second (ht : Current.BoundedTwist) {A : ℝ} (ha : 0 < A) (hav : Average A)
    (hk : 0 < K) (hp : Port K) :
    ∃ H : ℝ, 0 < H ∧ ∀ (β : Length.Band) (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d →
      (d:ℝ)*m β ≤ 1 → ∀ μ : Plan.Scale.State,
      Relay.harmonic β μ (move o (box d)) (move o (box s)) 2 ≤
        H * (amplitude (XY.freeState β) d / amplitude (XY.freeState β) s) := by
  obtain ⟨α,C,_,_,hc,hrow⟩ := Power.rows_of_current ht
  have hc' := zero_lt_one.trans_le hc
  have hx : 0 < C * ((8:ℕ):ℝ)^2 := by positivity
  have he := div_pos (by norm_num : (0:ℝ) < 1/2) hx
  obtain ⟨B,hb⟩ := step ht ha hav hk hp he
  refine ⟨max (C * ((4096:ℕ):ℝ)^2) (2*B),lt_of_lt_of_le (by positivity) (le_max_left ..),?_⟩
  intro β o s d hs hd hw μ
  have h := hrow β β.property d hw
  have hi := iterate (a := 8) (L := 4096) hw h (by decide) (by decide) he.le (div_mul_cancel₀ _ hx.ne').le hb hs hd
  obtain ⟨N,hN,hb'⟩ := ((eventually_ge_atTop (d+1)).and hi).exists
  apply (second_le β μ hd hN o).trans
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (h.free.amplitude_pos s)).mpr hb'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
end
