module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Row.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Warm

/-! # Assembling the once-advanced whole-plane readings over the physical rows -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy Ultra
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
  {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
  (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

attribute [local irreducible] restrict

private theorem row_error_bound (X : operators Wave.Layer) (ξ η : sections (family ν))
    (i : ℕ) (q : ℕ × ℕ) :
    ‖(act (advance hν) (act X (push ν ξ))).val (i, q) - (push ν η).val (i, q)‖ ≤
      ‖rowImage hν X i (ξ.val i) q - η.val i‖ := by
  have ha : (advance hν).val (i, q) = transfer (step hν) (i, q) := by
    change transfer (step hν) (i, q) ^ (1 : ℕ) = _
    exact pow_one _
  have hφ : (act (advance hν) (act X (push ν ξ))).val (i, q) =
      restrict ν (i, q) (rowImage hν X i (ξ.val i) q) := by
    rw [act_apply, ha, act_apply, push_apply, transfer_apply, rowImage]
  rw [hφ, push_apply, ← map_sub]
  exact ((restrict ν (i, q)).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (restrict_bound ν (i, q)))

private theorem vector_eq_of_nested_error {E : Index → Type*} [∀ p, NormedAddCommGroup (E p)]
    [∀ p, InnerProductSpace ℂ (E p)] (x y : sections E)
    (h : ∀ᶠ i in U, Tendsto (fun q : ℕ × ℕ => ‖x.val (i, q) - y.val (i, q)‖) W (𝓝 0)) :
    vector (nested U W) x = vector (nested U W) y := by
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  apply tendsto_nhds_unique (norm_vector (nested U W) (x - y))
  exact tendsto_nested (g := fun _ => (0 : ℝ)) h tendsto_const_nhds

private theorem vector_eq_of_nested_bound {E : Index → Type*} [∀ p, NormedAddCommGroup (E p)]
    [∀ p, InnerProductSpace ℂ (E p)] (x y : sections E) (b : ℕ → ℕ × ℕ → ℝ)
    (hb : ∀ i q, ‖x.val (i, q) - y.val (i, q)‖ ≤ b i q)
    (h : ∀ᶠ i in U, Tendsto (b i) W (𝓝 0)) :
    vector (nested U W) x = vector (nested U W) y :=
  vector_eq_of_nested_error x y <|
    h.mono fun i hi => squeeze_zero (fun _ => norm_nonneg _) (hb i) hi

private theorem assemble_advanced (X : operators Wave.Layer) (ξ η : sections (family ν))
    (h : ∀ᶠ i in U, Tendsto (rowImage hν X i (ξ.val i)) W (𝓝 (η.val i))) :
    vector (nested U W) (act (advance hν) (act X (push ν ξ))) =
      vector (nested U W) (push ν η) := by
  refine vector_eq_of_nested_bound (E := Wave.Layer) (act (advance hν) (act X (push ν ξ))) (push ν η)
    (fun i q => ‖rowImage hν X i (ξ.val i) q - η.val i‖) (row_error_bound hν X ξ η) ?_
  filter_upwards [h] with i hi
  simpa only [sub_self, norm_zero] using (hi.sub (tendsto_const_nhds (x := η.val i))).norm

private theorem bounded_row_limits (X : operators Wave.Layer) (ξ : sections (family ν))
    (hX : ∀ᶠ i in U, ∀ x : Whole ν, ∃ y, Tendsto (rowImage hν X i x) W (𝓝 y)) :
    ∃ η : sections (family ν), ∀ᶠ i in U, Tendsto (rowImage hν X i (ξ.val i)) W (𝓝 (η.val i)) := by
  obtain ⟨C, hC⟩ := X.property
  obtain ⟨M, hM⟩ := ξ.property
  have hbound (i : ℕ) (q : ℕ × ℕ) : ‖rowImage hν X i (ξ.val i) q‖ ≤ |C| * ‖ξ.val i‖ :=
    (rowImage_bound hν X i (ξ.val i) q).trans
      (mul_le_mul_of_nonneg_right ((hC (i, q)).trans (le_abs_self C)) (norm_nonneg _))
  have hlim (i : ℕ) : ∃ y : Whole ν, ‖y‖ ≤ |C| * ‖ξ.val i‖ ∧
      ((∃ z, Tendsto (rowImage hν X i (ξ.val i)) W (𝓝 z)) →
        Tendsto (rowImage hν X i (ξ.val i)) W (𝓝 y)) := by
    by_cases hi : ∃ z, Tendsto (rowImage hν X i (ξ.val i)) W (𝓝 z)
    · obtain ⟨y, hy⟩ := hi
      exact ⟨y, le_of_tendsto hy.norm (.of_forall (hbound i)), fun _ => hy⟩
    · exact ⟨0, by simpa only [norm_zero] using mul_nonneg (abs_nonneg C) (norm_nonneg (ξ.val i)),
        fun h => (hi h).elim⟩
  choose y hy hty using hlim
  let η : sections (family ν) :=
    ⟨y, ⟨|C| * |M|, fun i => (hy i).trans
      (mul_le_mul_of_nonneg_left ((hM i).trans (le_abs_self M)) (abs_nonneg C))⟩⟩
  exact ⟨η, hX.mono fun i hi => hty i (hi (ξ.val i))⟩

private theorem advance_mem_of_row_limits (X : operators Wave.Layer)
    (hX : ∀ᶠ i in U, ∀ x : Whole ν, ∃ y, Tendsto (rowImage hν X i x) W (𝓝 y))
    (x : Space U (family ν)) :
    operator (nested U W) (advance hν) (operator (nested U W) X (embed hν (nested_le U hW) x)) ∈
      LinearMap.range (embed hν (nested_le U hW)).toLinearMap := by
  let V := nested U W
  let J := embed hν (nested_le U hW)
  let A := operator V (advance hν)
  let T := operator V X
  change A (T (J x)) ∈ LinearMap.range J.toLinearMap
  have hc : IsClosed {y : Space U (family ν) | A (T (J y)) ∈ LinearMap.range J.toLinearMap} :=
    J.isometry.isClosedEmbedding.isClosed_range.preimage (A.continuous.comp (T.continuous.comp J.continuous))
  refine (dense_vector U).induction_on (p := fun y => A (T (J y)) ∈ LinearMap.range J.toLinearMap)
    x hc ?_
  intro ξ
  obtain ⟨η, hη⟩ := bounded_row_limits hν X ξ hX
  refine ⟨vector U η, ?_⟩
  change J (vector U η) = A (T (J (vector U ξ)))
  calc
    _ = vector V (push ν η) := embed_vector hν (nested_le U hW) η
    _ = vector V (act (advance hν) (act X (push ν ξ))) := (assemble_advanced hν X ξ η hη).symm
    _ = A (vector V (act X (push ν ξ))) := (operator_vector V (advance hν) _).symm
    _ = A (T (vector V (push ν ξ))) := congrArg A (operator_vector V X _).symm
    _ = _ := congrArg (fun z => A (T z)) (embed_vector hν (nested_le U hW) ξ).symm

/-- Strong convergence at each fixed supported row suffices for the physical
sector to lie in the embedded whole plane. -/
theorem physical_of_rows {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    (hrow : ∀ X i B, rowOn W X i B → ∀ x : Whole ν, ∃ y, Tendsto (rowImage hν X i x) W (𝓝 y)) :
    physical hν (nested_le U hW) ht ≤ core hν (nested_le U hW) t := by
  refine physical_le_core_of_advance hν (nested_le U hW) ht ?_
  intro X hread x
  obtain ⟨P, hP, hOn⟩ := hread
  refine advance_mem_of_row_limits hν hW X ?_ x
  filter_upwards [hP.rowOn hW hOn] with i hi
  obtain ⟨B, hB⟩ := hi
  exact hrow X i B hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
