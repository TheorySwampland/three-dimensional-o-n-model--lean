module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Level

/-! The weight of the vacuum at given squared radii, traceaxis/active.md (4), and the
means at these radii as ratios of mixtures of planar tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal NNReal
open StatisticalMechanics.LeeYang (mean partition)
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (labels table)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (Reading Z act mix measurable_Z)
open QuantumFieldTheory.SpinField.Critical.Charge (coord Transverse spinProj)
open Duration Duration.Cut

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {q : I → ℝ} {G : (I → Transverse i j) → ℝ} {P M : Multiset (I → ℝ)}

/-- The unnormalized vacuum of the vector model at the squared radii `q`. -/
def vacancy (g : Bridge.Graph I E) (i j : Fin N) : Reading I :=
  blend (flat I i j) (tilt g fun _ => 1) (Z g)

theorem measurable_vacancy (g : Bridge.Graph I E) (i j : Fin N) : Measurable (vacancy g i j) :=
  measurable_blend _ (measurable_tilt g continuous_const) (measurable_Z g)

/-- The factor between mixtures at the radii `q` and moments of the vector model. -/
def factor (i j : Fin N) (q : I → ℝ) : ℝ≥0∞ :=
  scale i j ^ Fintype.card I * ENNReal.ofReal |(LinearMap.det (dilate i j q))⁻¹|

theorem factor_ne_zero (i j : Fin N) (hq : ∀ x, 0 < q x) : factor i j q ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (scale_ne_zero i j))
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (dilate_det hq)))).ne'

theorem factor_ne_top (i j : Fin N) (q : I → ℝ) : factor i j q ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top (scale_ne_top i j)) ENNReal.ofReal_ne_top

theorem continuous_dilate (hG : Continuous G) : Continuous fun τ => G (dilate i j q τ) :=
  hG.comp (LinearMap.continuous_of_finiteDimensional _)

/-- A mixture at the radii `q` is a moment of the stretched graph. -/
theorem factor_blend (h : i ≠ j) (g : Bridge.Graph I E) (hq : ∀ x, 0 < q x) (hG : Continuous G)
    (h₀ : 0 ≤ G) (f : Cut.Poly I) :
    factor i j q * blend (flat I i j) (tilt g G) (Duration.Cut.value g f) q =
      ENNReal.ofReal (moment (stretch g q) h (fun τ => G (dilate i j q τ)) (dye q f)) := by
  have hq₀ : 0 ≤ q := fun x => (hq x).le
  have ht : (fun τ : I → Transverse i j => tilt g G (dilate i j q τ)) =
      tilt (stretch g q) fun τ => G (dilate i j q τ) := by
    funext τ
    rw [tilt, tilt, drift_dilate]
  have hv : (fun s => Duration.Cut.value g f (q * s)) =
      Duration.Cut.value (stretch g q) (dye q f) := funext fun s => (value_dye g hq₀ f).symm
  have hd := blend_dilate (i := i) (j := j) hq (measurable_tilt g hG) (measurable_value g f)
  rw [ht, hv] at hd
  rw [moment_blend _ h (continuous_dilate hG) (fun τ => h₀ (dilate i j q τ)), ← hd, factor, mul_assoc]
  rfl

theorem moment_level (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : 0 ≤ q) (hP : ∀ f ∈ P, 0 ≤ f)
    (hM : ∀ f ∈ M, 0 ≤ f) :
    moment (stretch (graph u v J hJ) q) h (fun τ => G (dilate i j q τ)) (dye q (tablet P M)) =
      level u v J i j q G P M * partition (N := N) (exchange u v (dim u v J q)) := by
  have hz := (LeeYang.partition_pos (continuous_exchange (u := u) (v := v)
    (J := dim u v J q) N)).ne'
  rw [level, mean, div_mul_cancel₀ _ hz]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change (Cut.planar (fun x => coord i j (σ x)) (dye q (tablet P M))).re * _ * _ = _
  rw [planar_dye hq, planar_tablet hP hM]
  rfl

theorem moment_vacancy (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) :
    factor i j q * vacancy (graph u v J hJ) i j q =
      ENNReal.ofReal (partition (N := N) (exchange u v (dim u v J q))) := by
  have hf := factor_blend (G := fun _ => 1) h (graph u v J hJ) hq continuous_const
    (fun _ => zero_le_one) 1
  rw [show Duration.Cut.value (graph u v J hJ) 1 = Z (graph u v J hJ) from
    funext (value_one _)] at hf
  rw [vacancy, hf, map_one]
  refine congrArg ENNReal.ofReal (integral_congr_ae (.of_forall fun σ => ?_))
  change (Cut.planar (fun x => coord i j (σ x)) 1).re * 1 * _ = _
  rw [map_one, Complex.one_re, one_mul, one_mul]
  rfl

theorem vacancy_ne_zero (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) :
    vacancy (graph u v J hJ) i j q ≠ 0 := fun hz => by
  have hm := moment_vacancy (u := u) (v := v) h hJ hq
  rw [hz, mul_zero] at hm
  exact absurd (ENNReal.ofReal_eq_zero.mp hm.symm) (not_le.mpr (LeeYang.partition_pos
    (continuous_exchange (u := u) (v := v) (J := dim u v J q) N)))

theorem vacancy_ne_top (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) :
    vacancy (graph u v J hJ) i j q ≠ ⊤ := fun hz => by
  have hm := moment_vacancy (u := u) (v := v) h hJ hq
  rw [hz, ENNReal.mul_top (factor_ne_zero i j hq)] at hm
  exact ENNReal.ofReal_ne_top hm.symm

theorem level_nonneg (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : 0 ≤ q) (hG : Continuous G) (h₀ : 0 ≤ G)
    (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f) : 0 ≤ level u v J i j q G P M := by
  have hm := moment_nonneg (stretch (graph u v J hJ) q) h (continuous_dilate (q := q) hG)
    (fun τ => h₀ (dilate i j q τ)) (dye q (tablet P M))
  rw [moment_level h hJ hq hP hM] at hm
  exact nonneg_of_mul_nonneg_left hm (LeeYang.partition_pos
    (continuous_exchange (u := u) (v := v) (J := dim u v J q) N))

/-- The mean at the squared radii `q`, times the vacuum, is a mixture of planar tables. -/
theorem level_vacancy (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hG : Continuous G)
    (h₀ : 0 ≤ G) (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f) :
    ENNReal.ofReal (level u v J i j q G P M) * vacancy (graph u v J hJ) i j q =
      blend (flat I i j) (tilt (graph u v J hJ) G)
        (Duration.Cut.value (graph u v J hJ) (tablet P M)) q := by
  have hq₀ : 0 ≤ q := fun x => (hq x).le
  refine (ENNReal.mul_right_inj (factor_ne_zero i j hq) (factor_ne_top i j q)).mp ?_
  rw [mul_left_comm, moment_vacancy h hJ hq, factor_blend h _ hq hG h₀,
    moment_level h hJ hq₀ hP hM,
    ENNReal.ofReal_mul (level_nonneg h hJ hq₀ hG h₀ hP hM)]

omit [Fintype I] [Fintype E] in
theorem dim_one (u v : E → I) (J : E → ℝ) : dim u v J 1 = J := by
  funext e
  simp [dim]

omit [Fintype I] [Fintype E] in
theorem shade_one (f : I → ℝ) : shade 1 f = f := by
  funext x
  simp [shade]

/-- At the squared radius one the mean is the one of the original model. -/
theorem level_one (G : (I → Transverse i j) → ℝ) (P M : Multiset (I → ℝ)) :
    level u v J i j 1 G P M = mean (exchange u v J) fun σ =>
      (labels i j P M σ).re * G fun x => (spinProj i j (σ x)).val := by
  have hs : shade (1 : I → ℝ) = id := funext shade_one
  simp only [level, dim_one, hs, Multiset.map_id, Pi.one_apply, Real.sqrt_one, one_smul]

/-- Without a transverse reading the mean is a table of the dimmed model. -/
theorem level_table (q : I → ℝ) (P M : Multiset (I → ℝ)) :
    level u v J i j q (fun _ => 1) P M =
      table u v (dim u v J q) i j (P.map (shade q)) (M.map (shade q)) := by
  simp only [level, mul_one]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
