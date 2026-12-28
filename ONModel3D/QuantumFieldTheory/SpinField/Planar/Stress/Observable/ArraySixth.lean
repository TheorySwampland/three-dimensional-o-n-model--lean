module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ArrayMoment

/-!
# The sixth norm of projected first moments

Spatial symmetry is exact in the free cube. Jensen's inequality contracts
each internally averaged first moment before summation over the cube group.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {ν : Grid.Law} {r : ℕ} {W : Site → Observable} {H : ℝ} {X : Observable}

private theorem sixth_bounded (h : IsBoundedObservable X) :
    IsBoundedObservable (fun σ => ‖X σ‖ ^ 6) := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h.1.norm.pow_const _, C ^ 6, fun σ => ?_⟩
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖X σ‖ ^ 6), Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC _) _

private theorem sixth_pointwise (h : IsBoundedObservable X) (σ : SpinConfiguration 2) :
    ‖internalAverage X σ‖ ^ 6 ≤ internalAverage (fun τ => ‖X τ‖ ^ 6) σ := by
  have hi {Y : Observable} (hY : IsBoundedObservable Y) :
      Integrable (fun g => Y (rotateConfig (spinAction g) σ)) (uniformGroup 2).toMeasure := by
    obtain ⟨C, hC⟩ := hY.2
    have hm := hY.1.comp ((continuous_group_config 2).comp
      (continuous_id.prodMk (continuous_const (y := σ)))).measurable
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hC _))
  let f := fun g => X (rotateConfig (spinAction g) σ)
  have hf : Integrable f (uniformGroup 2).toMeasure := hi h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 6).trans ?_
  exact (convexOn_pow (𝕜 := ℝ) 6).map_integral_le
    (continuous_pow 6).continuousOn isClosed_Ici
    (.of_forall fun _ => norm_nonneg _) hf.norm (hi (sixth_bounded h))

theorem rotated_sixth_le (g : CubeAction) (hb : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) :
    lpNorm (fun σ => internalAverage X (σ ∘ permuteCell g)) 6 (freeCube r).toMeasure ≤
      lpNorm X 6 (freeCube r).toMeasure := by
  have hm := (hb.internalAverage.reindex (permuteCell g)).1
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hb.1.aestronglyMeasurable]
  apply Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) _ (by positivity)
  norm_num
  have hd : DependsOn (fun σ => ‖X σ‖ ^ 6) (box r : Set Site) :=
    fun _ _ e => congrArg (fun z : ℝ => ‖z‖ ^ 6) (hs e)
  refine (integral_signedPermutation (freeCube_cubic r) g.1 g.2
    (sixth_bounded hb.internalAverage).1).le.trans ?_
  change _ ≤ ∫ σ, ‖X σ‖ ^ 6 ∂(freeCube r).toMeasure
  rw [← integral_freeCube_internalAverage (sixth_bounded hb) hd]
  exact integral_mono ((sixth_bounded hb.internalAverage).integrable _)
    ((sixth_bounded hb).internalAverage.integrable _) (sixth_pointwise hb)

theorem RawArrayBound.project_first (h : RawArrayBound ν r W H) (p : Part) (i : Fin 3) :
    MemLp (first r (projectArray p W) i) 6 (freeCube (2*r)).toMeasure ∧
      lpNorm (first r (projectArray p W) i) 6 (freeCube (2*r)).toMeasure ≤ projectCost p * H * r := by
  let μ := (freeCube (2*r)).toMeasure
  let Y (g : CubeAction) : Observable := fun σ =>
    internalAverage (first r W (g.1 i)) (σ ∘ permuteCell g)
  let a (g : CubeAction) := cellWeight p g * (direction (g.2 i) : ℝ)
  have hi (g) (_ : g ∈ Finset.univ) : MemLp (a g • Y g) 6 μ := by
    have hb : IsBoundedObservable (a g • Y g) :=
      ((h.first_bounded (g.1 i)).internalAverage.reindex (permuteCell g)).smul _
    obtain ⟨C, hC⟩ := hb.2
    exact MemLp.of_bound hb.1.aestronglyMeasurable C
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hC _))
  rw [first_projectArray p h.bounded]
  refine ⟨memLp_finsetSum' _ hi, (lpNorm_sum_le hi (by norm_num)).trans ?_⟩
  rw [projectCost, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ => ?_
  have ha : |a g| = |cellWeight p g| := by
    cases e : g.2 i <;> simp [a, e, direction]
  rw [lpNorm_const_smul, show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_eq_abs, ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((rotated_sixth_le g (h.first_bounded _)
    (dependsOn_box_mono (by omega : r ≤ 2*r) (h.first_support _))).trans (h.first_le _))
    (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
