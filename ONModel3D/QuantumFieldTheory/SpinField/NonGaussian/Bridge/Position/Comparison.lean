module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Insertion

/-! The finite-volume same-side comparison. The four extra insertions
are paired with the same mirror used to fold all the interaction terms.
The sites and all the extra labels may coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Fold

open MeasureTheory StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} (F : Fold I)

def flipAngles : (I → Circle) →* (I → Circle) where
  toFun z := z ∘ F.mirror
  map_one' := rfl
  map_mul' _ _ := rfl

variable [Fintype I]

theorem integral_flip {f : (I → Circle) → ℝ} (hf : Continuous f) :
    (∫ z, f (z ∘ F.mirror) ∂product I) = ∫ z, f z ∂product I := by
  have hc : Continuous F.flipAngles := continuous_pi fun i => continuous_apply (F.mirror i)
  have he : Function.Involutive F.flipAngles := fun z => funext fun i => congrArg z (F.involutive i)
  have hp : MeasurePreserving F.flipAngles (product I) (product I) :=
    MonoidHom.measurePreserving hc he.surjective rfl
  exact (integral_map hp.aemeasurable hf.aestronglyMeasurable).symm.trans (by rw [hp.map_eq])

variable [Fintype E] (g : Graph I E)

/-- A comparison test with a nonnegative folded expansion. -/
theorem reflected_nonneg (hg : F.Compatible g) {f : (I → Circle) → ℝ}
    (hf : Continuous f) (p : Charge (Option I)) (x y : Option I)
    (d : List (Option I × Option I)) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ z, f (F.angles z) + f (F.angles z ∘ F.mirror) = c * probe p x y none d z) :
    0 ≤ ∫ z, f z * angleWeight g.charge g.coupling 1 z ∂product I := by
  have hpos : 0 ≤ ∫ z, probe p x y none d z * Real.exp (F.interaction g z) ∂law I :=
    integral_exp_nonneg _ _ _ (F.rate_nonneg g) p x y none d
  let A := fun z => f z * angleWeight g.charge g.coupling 1 z
  have hA : Continuous A := hf.mul (continuous_angleWeight _ _ _)
  have hB : Continuous fun z => A (z ∘ F.mirror) :=
    hA.comp (continuous_pi fun i => continuous_apply (F.mirror i))
  have hr : (∫ z, A z ∂product I) + (∫ z, A z ∂product I) =
      c * Real.exp (F.shift g) * ∫ z, probe p x y none d z *
        Real.exp (F.interaction g z) ∂law I := by
    nth_rw 2 [← F.integral_flip hA]
    rw [← integral_add (hA.integrable_of_hasCompactSupport (.of_compactSpace _))
        (hB.integrable_of_hasCompactSupport (.of_compactSpace _)),
      ← F.integral_angles (f := fun z => A z + A (z ∘ F.mirror)) (hA.add hB),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [A]
    rw [angleWeight_eq,angleWeight_eq,hg.energy_eq,← add_mul,he,F.energy_fold g hg,
      Real.exp_add]
    ring
  have hn := (mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) hpos).trans_eq hr.symm
  exact nonneg_of_mul_nonneg_right (by rw [two_mul]; exact hn) zero_lt_two

theorem panel_le (hg : F.Compatible g) {k m : ℕ}
    (hk : k = 1 ∨ k = 2) (hm : m = 1 ∨ m = 2)
    {u v : I} (hu : F.level u ≤ 0) (hv : F.level v ≤ 0)
    (i j : Option I) :
    angleAverage g.charge g.coupling 1 (panel F.mirror k m u (F.mirror v) i j) ≤
      angleAverage g.charge g.coupling 1 (panel F.mirror k m u v i j) := by
  have h := F.reflected_nonneg g hg ((continuous_panel F.mirror k m u v i j).sub
    (continuous_panel F.mirror k m u (F.mirror v) i j))
    (F.centerCharge k m u v i j) (F.pin u) (F.pin v) (F.marks k m u v i j)
    (c := 16 * k * m) (by positivity) (F.panel_difference hk hm hu hv i j)
  have hi (b) : Integrable (fun z =>
      panel F.mirror k m u b i j z * angleWeight g.charge g.coupling 1 z) (product I) :=
    ((continuous_panel _ _ _ _ _ _ _).mul
      (continuous_angleWeight _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [Pi.sub_apply,sub_mul] at h
  rw [integral_sub (hi _) (hi _)] at h
  exact div_le_div_of_nonneg_right (sub_nonneg.mp h) (partition_pos _ _ _).le

theorem fourier_panel (k m : ℕ) (u v : I) (i j : Option I) :
    angleAverage g.charge g.coupling 1 (panel F.mirror k m u v i j) =
      fourier g.charge g.coupling (insertion k m u v i j) +
      fourier g.charge g.coupling (insertion k m u v (i.map F.mirror) j) +
      (fourier g.charge g.coupling (insertion k m u v i (j.map F.mirror)) +
       fourier g.charge g.coupling (insertion k m u v (i.map F.mirror) (j.map F.mirror))) := by
  have hi (p : Charge I) : Integrable (fun z =>
      re (p z) * angleWeight g.charge g.coupling 1 z) (product I) :=
    ((continuous_re.comp (map_continuous p)).mul
      (continuous_angleWeight _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [angleAverage,panel,add_mul,fourier,coefficient]
  rw [integral_add (by exact (hi _).add (hi _)) (by exact (hi _).add (hi _)),integral_add (hi _) (hi _),
    integral_add (hi _) (hi _),add_div,add_div,add_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Fold
end
