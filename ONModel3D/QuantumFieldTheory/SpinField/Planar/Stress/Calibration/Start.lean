module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Initial

/-!
# Starting the calibration from a single prediction radius

The antipodal reading is already known at every sufficiently large fixed
ratio, with the template width sent to infinity first. Use the finite
comparison on each doubling interval separately. This propagates the
initial bound without requiring a separate mirror estimate on all widths.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction (PredictionComparison initial_prediction_bound)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B ε C M : ℝ}
    {z : Spacing → Spacing} {c : Part}

/-- The initial interval may pay a constant depending on the first fixed ratio. -/
theorem Shell.Initial.interval (hi : Shell.Initial Δ B z c)
    (hε : 0 ≤ ε) (hc : PredictionComparison IsBoundedObservable)
    {K : ℕ} (hK : 0 < K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R : ℕ+ in atTop, PredictionBound ε (16 * R.val)
      (K * (16 * R.val)) (template Δ B z R (polarization c)) M := by
  obtain ⟨A, hA, ha⟩ := hi
  obtain ⟨D, hD, hd⟩ := hc
  have ht : Tendsto (fun R : ℕ+ => 16 * R.val) atTop atTop :=
    tendsto_atTop_mono (fun R => Nat.le_mul_of_pos_left R.val (by decide : 0 < 16))
      tendsto_PNat_val_atTop_atTop
  refine ⟨(K : ℝ) ^ 3 * D * A, by positivity, ?_⟩
  filter_upwards [ha, ht.eventually hd] with R hR hcmp
  let r := 16 * R.val
  let U := template Δ B z R (polarization c)
  have hr : 0 < r := Nat.mul_pos (by decide) R.pos
  have hu := hcmp U (template_bounded Δ B z R (polarization c))
    (dependsOn_box_mono (Nat.le_mul_of_pos_left R.val (by decide : 0 < 16))
      (template_dependsOn Δ B z R (polarization c)))
  refine (initial_prediction_bound hε (Nat.mul_pos hK hr) hD.le
    (fun k hk _ => hu k hk)).mono ?_
  calc
    _ = (K : ℝ) ^ 3 * D * ((r : ℝ) ^ 3 * prediction U r) := by
      rw [Nat.cast_mul, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)

theorem TemplateStart.mono_bound {M' : ℝ} (h : TemplateStart ν Δ B z c ε M) (hle : M ≤ M') :
    TemplateStart ν Δ B z c ε M' := by
  intro d hd K₀
  obtain ⟨K, hK, hk⟩ := h d hd K₀
  exact ⟨K, hK, hk.mono fun R hR => ⟨hR.1.mono hle, hR.2⟩⟩

theorem common_template_start (h : ∀ c, ∃ M, TemplateStart ν Δ B z c ε M) :
    ∃ M, ∀ c, TemplateStart ν Δ B z c ε M := by
  obtain ⟨A, hA⟩ := h .diagonal
  obtain ⟨F, hF⟩ := h .shear
  refine ⟨max A F, ?_⟩
  rintro (_ | _)
  · exact hA.mono_bound (le_max_left _ _)
  · exact hF.mono_bound (le_max_right _ _)

/-- With bounded antipodal reading, one comparison step preserves the same
envelope constant. -/
private theorem preserve_interval {r n : ℕ} {X : Observable}
    (hε : 0 ≤ ε) (hn : 0 < n)
    (hb : BoxComparison ν Δ c ε C (1 / 2) r n)
    (hX : Admissible c X) (hs : DependsOn X (box r : Set Site))
    (hm : PredictionBound ε r n X M) (hM : 4 * |C| ≤ M)
    (hread : |antipodal ν Δ c X n - 1| ≤ 1) :
    PredictionBound ε r (2 * n) X M := by
  have hh : |antipodal ν Δ c X n| ≤ 2 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hread
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ha : (1 / 2 : ℝ) ^ ε ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hε
  refine hm.double hε hn (mul_le_of_le_one_left hm.nonneg ha) fun k hnk hk => ?_
  refine (hb n le_rfl X hX hs M hm k hnk hk).2.trans ?_
  have hc := mul_le_mul (le_abs_self C) hh (abs_nonneg _) (abs_nonneg _)
  linarith

/-- The one-wall estimate and the measured antipodal start suffice for
the full family of initial bounds. Each finite chain of doublings uses a
single eventual width threshold, without exchanging the two limits. -/
theorem templateStart_of_initial (hε : 0 ≤ ε)
    (hf : FiniteComparison ν Δ c ε C) (hc : PredictionComparison IsBoundedObservable)
    (hi : Shell.Initial Δ B z c)
    (ha : ∀ d : ℝ, 0 < d → ∀ᶠ K : ℕ in atTop, ∀ᶠ R : ℕ+ in atTop,
      |antipodal ν Δ c (template Δ B z R (polarization c)) (K * (16 * R.val)) - 1| ≤ d) :
    ∃ M, TemplateStart ν Δ B z c ε M := by
  obtain ⟨J, hJ, hcomp⟩ := hf (1 / 2) (by norm_num)
  obtain ⟨L, hL⟩ := eventually_atTop.1 (ha 1 one_pos)
  let K₀ := max J L
  have hK₀ : 0 < K₀ := hJ.trans_le (le_max_left _ _)
  obtain ⟨F, _, hF⟩ := hi.interval hε hc hK₀
  let A := max F (4 * |C|)
  let P := fun K : ℕ => ∀ᶠ R : ℕ+ in atTop,
    PredictionBound ε (16 * R.val) (K * (16 * R.val)) (template Δ B z R (polarization c)) A
  have chain (j : ℕ) : ∃ K, K₀ + j ≤ K ∧ P K := by
    induction j with
    | zero =>
      exact ⟨K₀, le_rfl, hF.mono fun _ hR => hR.mono (le_max_left _ _)⟩
    | succ j ih =>
      obtain ⟨K, hK, hu⟩ := ih
      have hK' : K₀ ≤ K := (Nat.le_add_right _ _).trans hK
      have hpos := hK₀.trans_le hK'
      refine ⟨2 * K, by omega, ?_⟩
      have ha₁ := hL K ((le_max_right _ _).trans hK')
      unfold P at hu ⊢
      filter_upwards [hu, ha₁] with R hR hR'
      have hr : 0 < 16 * R.val := Nat.mul_pos (by decide) R.pos
      have hb := (hcomp _ hr).later (Nat.mul_le_mul_right _ ((le_max_left J L).trans hK'))
      rw [Nat.mul_assoc]
      exact preserve_interval hε (Nat.mul_pos hpos hr) hb (admissible_template Δ B z R c)
        (dependsOn_box_mono (Nat.le_mul_of_pos_left R.val (by decide : 0 < 16))
          (template_dependsOn Δ B z R (polarization c))) hR (le_max_right _ _) hR'
  refine ⟨A, fun d hd K₁ => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha d hd)
  obtain ⟨K, hK, hp⟩ := chain (max K₁ N)
  exact ⟨K, by omega, hp.and (hN K (by omega))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
