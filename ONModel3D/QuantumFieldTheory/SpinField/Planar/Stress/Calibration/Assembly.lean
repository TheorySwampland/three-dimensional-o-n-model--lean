module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Linear

/-!
# Assembling the two cubic calibrations

Only the existence of a power-saving subtraction is used for each admissible
observable. Its coefficient, linearity and the common cutoff are derived here.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
  {D : Calibration} {c : Part} {V X : Observable} {w : ℕ → ℝ} {η : ℝ}

theorem powerSaving_iff (hη : 0 < η) (hp : ∀ n, 0 < w n) (hs : Slow w)
    (hex : ∃ t, PowerSaving ν Δ c V w η X t) (t : ℝ) :
    t = leading ν Δ c w X ↔ PowerSaving ν Δ c V w η X t := by
  obtain ⟨s, h⟩ := hex
  exact ⟨fun ht => (ht.trans (h.eq_leading hp hs hη).symm).symm ▸ h,
    fun h' => h'.eq_leading hp hs hη⟩

/-- The two types share a cutoff, although their convergence need not have a common rate. -/
theorem exists_template_cutoff {L : Part → ℕ+ → ℝ} {w : Part → ℕ → ℝ}
    (hp : ∀ c n, 0 < w c n)
    (hl : ∀ c, Tendsto (fun R : ℕ+ => L c R * w c R.val) atTop (𝓝 1)) :
    ∃ N : ℕ, ∀ c (R : ℕ+), N ≤ R.val → 0 < L c R := by
  have hpos (c : Part) : ∀ᶠ R : ℕ+ in atTop, 0 < L c R := by
    filter_upwards [(hl c).eventually (lt_mem_nhds zero_lt_one)] with R hR
    exact pos_of_mul_pos_left hR (hp c R.val).le
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hpos .diagonal)
  obtain ⟨F, hF⟩ := eventually_atTop.1 (hpos .shear)
  refine ⟨max A.val F.val, ?_⟩
  rintro (_ | _) R hR
  · exact hA R ((PNat.coe_le_coe _ _).mp ((max_le_iff.mp hR).1))
  · exact hF R ((PNat.coe_le_coe _ _).mp ((max_le_iff.mp hR).2))

/-- Assemble both cubic components using the measured factors and the ratio limits. -/
theorem exists_calibrated_of_ratio (base : Part → ℕ+) (w : Part → ℕ → ℝ)
    (hp : ∀ c n, 0 < w c n)
    (hread : ∀ c, ∀ᶠ n in atTop, w c n =
      antipodal ν Δ c (template Δ B z (base c) (polarization c)) n)
    (hs : ∀ c, Slow (w c)) (hη : 0 < η)
    (hex : ∀ c X, Admissible c X → ∃ t,
      PowerSaving ν Δ c (template Δ B z (base c) (polarization c)) (w c) η X t)
    (hl : ∀ c, Tendsto (fun R : ℕ+ =>
      leading ν Δ c (w c) (template Δ B z R (polarization c)) * w c R.val) atTop (𝓝 1)) :
    ∃ cutoff, Calibrated ν Δ B z ⟨base, w, fun c => leading ν Δ c (w c), cutoff⟩ := by
  obtain ⟨cutoff, hcut⟩ := exists_template_cutoff
    (L := fun c R => leading ν Δ c (w c) (template Δ B z R (polarization c))) hp hl
  refine ⟨cutoff, η, hη, fun c => ?_⟩
  exact ⟨hp c, hread c, hs c, leading_reference (hp c) (hread c), hcut c, hl c,
    leading_linear hη (hp c) (hs c) (hex c),
    fun X hX t => powerSaving_iff hη (hp c) (hs c) (hex c X hX) t⟩

/-- The finite part of a measured factor does not affect the limiting coefficient. -/
theorem leading_congr {u : ℕ → ℝ} (h : w =ᶠ[atTop] u) :
    leading ν Δ c w X = leading ν Δ c u X := by
  unfold leading limUnder
  apply congrArg
  exact Filter.map_congr ((EventuallyEq.refl _ (antipodal ν Δ c X)).div h)

/-- The same finite freedom applies to each subtraction estimate. -/
theorem PowerSaving.congr {u : ℕ → ℝ} {t : ℝ} (hs : PowerSaving ν Δ c V w η X t)
    (h : w =ᶠ[atTop] u) : PowerSaving ν Δ c V u η X t := by
  obtain ⟨C, hC, he⟩ := hs
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, h] with n hn en
  rwa [← en]

/-- Arbitrary replacement by one is used only at nonpositive early radii. -/
def positiveFactor (w : ℕ → ℝ) (n : ℕ) : ℝ := if 0 < w n then w n else 1

theorem positiveFactor_pos (w : ℕ → ℝ) (n : ℕ) : 0 < positiveFactor w n := by
  unfold positiveFactor
  split
  · assumption
  · exact one_pos

theorem positiveFactor_eventuallyEq (hp : ∀ᶠ n in atTop, 0 < w n) :
    positiveFactor w =ᶠ[atTop] w := hp.mono fun _ hn => ite_eq_left hn

/-- Starting directly with the antipodal sequence, the eventual sign suffices. -/
theorem exists_calibrated_of_antipodal (base : Part → ℕ+) (hη : 0 < η)
    (h : ∀ c,
      let U := fun R => template Δ B z R (polarization c)
      let V := U (base c)
      let w := antipodal ν Δ c V
      (∀ᶠ n in atTop, 0 < w n) ∧ Slow w ∧
      (∀ X, Admissible c X → ∃ t, PowerSaving ν Δ c V w η X t) ∧
      Tendsto (fun R : ℕ+ => leading ν Δ c w (U R) * w R.val) atTop (𝓝 1)) :
    let w := fun c => antipodal ν Δ c (template Δ B z (base c) (polarization c))
    ∃ cutoff, Calibrated ν Δ B z
      ⟨base, fun c => positiveFactor (w c), fun c => leading ν Δ c (w c), cutoff⟩ := by
  let w := fun c => antipodal ν Δ c (template Δ B z (base c) (polarization c))
  have eq (c : Part) : positiveFactor (w c) =ᶠ[atTop] w c :=
    positiveFactor_eventuallyEq (h c).1
  have heq (c : Part) : leading ν Δ c (positiveFactor (w c)) = leading ν Δ c (w c) :=
    funext fun _ => leading_congr (eq c)
  have hL : (fun c => leading ν Δ c (positiveFactor (w c))) =
      fun c => leading ν Δ c (w c) := funext heq
  change ∃ cutoff, Calibrated ν Δ B z
    ⟨base, fun c => positiveFactor (w c), fun c => leading ν Δ c (w c), cutoff⟩
  rw [← hL]
  refine exists_calibrated_of_ratio base _ (fun c => positiveFactor_pos (w c))
    eq (fun c => (h c).2.1.congr (eq c).symm) hη ?_ ?_
  · intro c X hX
    obtain ⟨t, ht⟩ := (h c).2.2.1 X hX
    exact ⟨t, ht.congr (eq c).symm⟩
  · intro c
    rw [heq c]
    refine (h c).2.2.2.congr' ?_
    filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eq c)] with R hR
    exact congrArg (_ * ·) hR.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
