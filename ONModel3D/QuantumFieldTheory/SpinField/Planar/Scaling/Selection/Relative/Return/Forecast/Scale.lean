module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Scale.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the precision at the physical aperture ratio before sending
the mesh to zero. This preserves the order of the two eventual bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open Filter MeasureTheory StatisticalMechanics Critical
open scoped Topology

def apertureRadius (r : ℝ) (a : Spacing) : ℕ := ⌊r/a.val⌋₊

def screenRadius (b : ℝ) (a : Spacing) : ℕ := ⌊b/(400*a.val)⌋₊

theorem tendsto_physical_radius {a : ℕ → Spacing} (ha : Vanishing a) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => c/(a n).val) atTop atTop := by
  have hu : Tendsto (fun n => (a n).val) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha,.of_forall fun n => (a n).property⟩
  simpa only [div_eq_mul_inv,Function.comp_apply] using
    (tendsto_inv_nhdsGT_zero.comp hu).const_mul_atTop hc

theorem tendsto_apertureRadius {a : ℕ → Spacing} (ha : Vanishing a) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => apertureRadius r (a n)) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_physical_radius ha hr)

theorem tendsto_screenRatio {a : ℕ → Spacing} (ha : Vanishing a) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => b/(400*(a n).val)) atTop atTop := by
  simpa only [div_div, mul_comm (a _).val] using
    tendsto_physical_radius ha (div_pos hb (by norm_num : (0:ℝ)<400))

theorem tendsto_screenRadius {a : ℕ → Spacing} (ha : Vanishing a) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => screenRadius b (a n)) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_screenRatio ha hb)

theorem screen_lower {b : ℝ} {a : Spacing} (h : 2 ≤ b/(400*a.val)) :
    b/(800*a.val) ≤ (screenRadius b a:ℝ) := by
  have hf := Nat.lt_floor_add_one (b/(400*a.val))
  change b/(400*a.val) < (screenRadius b a:ℝ)+1 at hf
  have he : b/(800*a.val) = (b/(400*a.val))/2 := by field_simp; ring
  rw [he]
  linarith only [hf,h]

theorem aperture_screen_ratio {a : Spacing} {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (h : 2 ≤ b/(400*a.val)) :
    (apertureRadius r a:ℝ)/screenRadius b a ≤ 800*(r/b) := by
  have ha : 0 < a.val := a.property
  have h₁ : (apertureRadius r a:ℝ) ≤ r/a.val := Nat.floor_le (by positivity)
  have h₂ := screen_lower h
  calc
    _ ≤ (r/a.val)/(b/(800*a.val)) := by gcongr
    _ = _ := by field_simp [ha.ne',hb.ne']

theorem calibrate {ν : ProbabilityMeasure (SpinConfiguration 2)} {κ : ℝ} (hκ : 0 < κ)
    (estimate : ∀ β ∈ Set.Ioo (0:ℝ) 1, ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ X : ℝ in atTop, ∀ B : ℕ, 1000 ≤ B → ∀ᶠ s : ℕ in atTop, ∀ p : Site,
        ∀ h : ℕ, 1 ≤ h → ∀ᶠ m : ℕ in atTop,
          controls ν p h m B s (C*((B:ℝ)+1)^6*(1/X^k+X^4*((h:ℝ)/s)^((2+κ)*β)))) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
      ∀ {a : ℕ → Spacing}, Vanishing a → ∀ {r b : ℝ}, 0 < r → r ≤ b →
      ∀ B : ℕ, 1000 ≤ B → ∀ᶠ n : ℕ in atTop, ∀ p : Site, ∀ᶠ m : ℕ in atTop,
        controls ν p (apertureRadius r (a n)) m B (screenRadius b (a n))
          (D*((B:ℝ)+1)^6*(r/b)^(2+ε)) := by
  obtain ⟨β,hβ,k,δ,ε,hδ,hε,hpow⟩ := scale_power hκ
  obtain ⟨C,hC,he⟩ := estimate β hβ k
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp he
  let A := max 1 X₀
  obtain ⟨D,hD,hbound⟩ := hpow A (le_max_left ..)
  refine ⟨ε,C*D,hε,mul_pos hC hD,?_⟩
  intro a ha r b hr hrb B hB
  have hb := hr.trans_le hrb
  have htr : 0 < r/b := div_pos hr hb
  have htr' : r/b ≤ 1 := (div_le_one hb).mpr hrb
  let X := A/(r/b)^δ
  have hX : A ≤ X := (hbound htr htr' (y := 0) le_rfl (by positivity)).1
  have hscr := (tendsto_screenRadius ha hb).eventually (hX₀ X ((le_max_right ..).trans hX) B hB)
  have hap := (tendsto_apertureRadius ha hr).eventually_ge_atTop 1
  have hflt := (tendsto_screenRatio ha hb).eventually_ge_atTop 2
  filter_upwards [hscr,hap,hflt] with n hn hn' hlarge p
  specialize hn p (apertureRadius r (a n)) hn'
  filter_upwards [hn] with m hm
  refine hm.mono ?_
  have h₀ := (hbound htr htr' (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (aperture_screen_ratio hr hb hlarge)).2
  exact (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ C*((B:ℝ)+1)^6)).trans_eq (by ring)

open NonGaussian (betaChi)

theorem physical_controls {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
      ∀ {a : ℕ → Spacing}, Vanishing a → ∀ {r b : ℝ}, 0 < r → r ≤ b →
      ∀ B : ℕ, 1000 ≤ B → ∀ᶠ n : ℕ in atTop, ∀ p : Site, ∀ᶠ m : ℕ in atTop,
        controls ν p (apertureRadius r (a n)) m B (screenRadius b (a n))
          (D*((B:ℝ)+1)^6*(r/b)^(2+ε)) := by
  obtain ⟨κ,hκ,h⟩ := scalar hν
  exact calibrate hκ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
