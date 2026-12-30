module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Phase

/-! Take the response in the marginal directions and normalize the outer
column with its formal inverse. The same projection is used at both visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology

variable {X G K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {U : Family ℕ X (X →L[ℝ] K)}
    {J : K →L[ℝ] G} {C : G →L[ℝ] K} {u : Family ℕ X X}

/-- Projection of the readings against the outer templates. -/
def outer_response (J : K →L[ℝ] G) (U : Family ℕ X (X →L[ℝ] K)) :
    Family ℕ X (X →L[ℝ] G) := fixed X J ⋄ U

theorem outer_origin (J : K →L[ℝ] G) (U : Family ℕ X (X →L[ℝ] K)) (n : ℕ) :
    origin (outer_response J U n) = J.comp (origin (U n)) :=
  Layer.origin_chain _ _ n

private theorem fixed_translate (J : K →L[ℝ] G) (hw : PositiveScale l w) (hd : d =O[l] w) :
    Translates l w d (fixed X J) (fixed X J) := by
  have hb : BoundedCoeff l (fixed X J) := bounded_constant _
  refine Translates.of_evaluation hb hb hw (hd.trans_tendsto hw.zero) ?_
  intro y _ N
  refine Eventually.of_forall fun m => ?_
  have he (v : ℕ × X → X) (z : ℕ × X) : jet (fixed X J ∘ Prod.fst) m v z = J := by
    simp only [jet_eq_sum,Finset.sum_range_succ',term,Function.comp_apply,fixed,
      constFormalMultilinearSeries_apply_succ,_root_.zero_apply,Finset.sum_const_zero,zero_add]
    rfl
  simp only [he,sub_self]
  exact isBigO_zero _ _

theorem response_of_outer [FiniteDimensional ℝ X] {D : X →L[ℝ] G}
    (hw : PositiveScale l w) (hd : d =O[l] w)
    (hU : BoundedCoeff l U) (hU' : BoundedCoeff l (fun n => U (n+1)))
    (ht : Translates l w d U (fun n => U (n+1))) (hJ : J.comp C = 1)
    (hi : Function.Injective D)
    (ho : Tendsto (fun n => origin (U n)) l (𝓝 (C.comp D))) :
    let R := outer_response J U
    Nondegenerate l R ∧ BoundedCoeff l R ∧ BoundedCoeff l (fun n => R (n+1)) ∧
      Translates l w d R (fun n => R (n+1)) ∧
      Tendsto (fun n => origin (U n) - C.comp (origin (R n))) l (𝓝 0) := by
  let R := outer_response J U
  have hb : BoundedCoeff l (fixed X J) := bounded_constant _
  have hr : Tendsto (fun n => origin (R n)) l (𝓝 D) := by
    have he := ((ContinuousLinearMap.compL ℝ X K G J).continuous.tendsto _).comp ho
    change Tendsto (fun n => J.comp (origin (U n))) l (𝓝 (J.comp (C.comp D))) at he
    rw [← ContinuousLinearMap.comp_assoc,hJ] at he
    exact he.congr fun n => (outer_origin _ _ n).symm
  refine ⟨Layer.of_limit hi hr,chain_bounded hb hU,chain_bounded hb hU',
    (fixed_translate J hw hd).chain ht hb hb hU hU' hw hd,?_⟩
  have hc := ((ContinuousLinearMap.compL ℝ X G K C).continuous.tendsto _).comp hr
  change Tendsto (fun n => C.comp (origin (R n))) l (𝓝 (C.comp D)) at hc
  simpa only [sub_self] using! ho.sub hc

/-- The normalized column has the reference value at the limit. The full
unnormalized column is recovered before passage to the drift ideal. -/
theorem normalized_column [FiniteDimensional ℝ X] [FiniteDimensional ℝ G]
    (hw : PositiveScale l w) (h₀ : (fun n => origin (u n)) =O[l] w)
    (hdim : finrank ℝ X = finrank ℝ G) (hU : BoundedCoeff l U)
    (hi : Nondegenerate l (outer_response J U))
    (ho : Tendsto (fun n => origin (U n) - C.comp (origin (outer_response J U n))) l (𝓝 0)) :
    ∃ T : Family ℕ X (G →L[ℝ] K), BoundedCoeff l T ∧
      Tendsto (fun n => origin (T n)) l (𝓝 C) ∧
      Close l w (T ⋄ outer_response J U) U ∧
      Modulo l w u (fixed X J ⋄ T) (identity ℕ X G) := by
  let R := outer_response J U
  have hJ : BoundedCoeff l (fixed X J) := bounded_constant _
  have hR : BoundedCoeff l R := chain_bounded hJ hU
  obtain ⟨B,hB,hid⟩ := hi.left hdim hR
  let T := U ⋄ B
  have he : Close l w (T ⋄ R) U := (chain_assoc _ _ _).trans (hid.before U)
  refine ⟨T,chain_bounded hU hB,cancel_limit hi hdim ?_,he,?_⟩
  · have hh := (he.modulo u).origin_limit (hw.pos.mono fun _ h => h.le) hw.zero
      (h₀.trans_tendsto hw.zero)
    simpa only [sub_add_sub_cancel,zero_add] using hh.add ho
  · apply Modulo.cancel_right _ hi hdim hR
    exact ((chain_assoc _ _ _).modulo u).trans
      (((he.modulo u).after hJ).trans ((identity_ok.after R).symm.modulo u))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
