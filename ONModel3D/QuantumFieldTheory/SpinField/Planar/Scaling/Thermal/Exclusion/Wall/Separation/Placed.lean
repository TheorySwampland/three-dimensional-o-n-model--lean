module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Reset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Exterior

/-! Positive insertions on opposite sides of a separating plane
preserve the corresponding tilted redraw exactly. The inserted
observables need not have a uniform lattice bound. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {A B D E : Set Site} {μ : Measure Spin} {p : Pair}

def Placed (A B : Set Site) (μ : Measure Spin) : Prop :=
  ∃ (Y Z : Reading) (C : ℝ), Valid Y ∧ Valid Z ∧ DependsOn Y A ∧ DependsOn Z B ∧
    ∀ X : Reading, (∫ σ, X σ ∂μ) = C * (∫ σ, Y σ * (Z σ * X σ) ∂vacuum)

theorem Placed.flip (h : Placed A B μ) : Placed B A μ := by
  obtain ⟨Y,Z,C,hy,hz,ha,hb,he⟩ := h
  refine ⟨Z,Y,C,hz,hy,hb,ha,fun X => (he X).trans ?_⟩
  exact congrArg (C * ·) (integral_congr_ae (.of_forall fun _ => mul_left_comm ..))

theorem Placed.side (h : Placed A B μ) (hs : Resets A D) (hd : D ⊆ A ∩ B) :
    Side A B E μ := by
  obtain ⟨Y,Z,C,hy,hz,ha,hb,he⟩ := h
  refine ⟨D,Z,hd,hz,hb,fun X hx _ => ?_⟩
  let T := tilt A D Z X
  have ht : Valid T := tilt_valid _ _ hz hx
  have hu : DependsOn T A := fun _ _ h => congrArg₂ (· / ·)
    (average_on (hd.trans Set.inter_subset_left) _ h)
    (average_on (hd.trans Set.inter_subset_left) _ h)
  have hw : (fun σ => Y σ * (Z σ * T σ)) = fun σ => Y σ * (T σ * Z σ) := by
    funext σ
    rw [mul_comm (Z σ)]
  rw [he,he,hs _ (hy.mul (hz.mul hx))]
  change _ = C * ∫ σ, Y σ * (Z σ * T σ) ∂vacuum
  rw [hw,hs _ (hy.mul (ht.mul hz))]
  refine congrArg (C * ·) (integral_congr_ae (.of_forall fun σ => ?_))
  rw [average_factor D _ ha,average_factor D _ ha,average_factor D _ hu]
  exact congrArg (Y σ * ·) (tilt_cancel A D hz hx σ).symm

private theorem scale (X : Observable) (hn : ∀ σ, 0 ≤ X σ) :
    ∃ (Y : Reading) (C : ℝ), Valid Y ∧
      (∀ A : Set Site, DependsOn X A → DependsOn Y A) ∧ ∀ σ, X σ = C * Y σ := by
  let C := ‖X‖ + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨fun σ => X σ / C,C,⟨X.continuous.measurable.div_const C,fun σ =>
    ⟨div_nonneg (hn σ) hc.le,(div_le_one hc).mpr ?_⟩⟩,
    fun _ hd _ _ he => congrArg (· / C) (hd he),fun σ => (mul_div_cancel₀ _ hc.ne').symm⟩
  exact (le_abs_self _).trans ((X.norm_coe_le_norm σ).trans (le_add_of_nonneg_right zero_le_one))

theorem Placed.pair (hx : DependsOn p.X A) (hy : DependsOn p.Y B) :
    Placed A B (fieldMeasure p).toMeasure := by
  obtain ⟨Y,C,hY,h₁,he⟩ := scale p.X p.near_nonneg
  obtain ⟨Z,K,hZ,h₂,hf⟩ := scale p.Y p.far_nonneg
  refine ⟨Y,Z,C*K,hY,hZ,h₁ _ hx,h₂ _ hy,fun X => ?_⟩
  change (∫ σ, X σ ∂vacuum.withDensity (fun σ => ENNReal.ofReal (p.source σ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul p.source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (p.source_nonneg _),smul_eq_mul,Pair.source,he,hf]
  ring

theorem Side.normalized {μ : FiniteMeasure Spin} (h : Side A B E μ.toMeasure)
    (hn : μ ≠ 0) : Side A B E (normalizedLaw μ).toMeasure := by
  let : Nonempty Spin := nonempty_of_isProbabilityMeasure vacuum
  obtain ⟨J,Y,hj,hy,hd,he⟩ := h
  refine ⟨J,Y,hj,hy,hd,fun X hx hs => ?_⟩
  unfold normalizedLaw
  rw [μ.toMeasure_normalize_eq_of_ne_zero hn,integral_smul_nnreal_measure,
    integral_smul_nnreal_measure,he X hx hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
