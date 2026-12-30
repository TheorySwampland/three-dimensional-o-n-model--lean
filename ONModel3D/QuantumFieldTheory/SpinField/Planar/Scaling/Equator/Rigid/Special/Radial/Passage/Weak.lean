module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Chain
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Order.LiminfLimsup

/-! A current after any strictly positive time is bounded. Thus one can
check the commutator on a total set on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace ComplexConjugate

variable {H E J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D : Set E}
    {U : ℝ → Motion H} {heat : ℝ → H →L[ℂ] H}

private theorem strong_limit (F : ℝ → H →L[ℂ] H) (f : H → H)
    (h : ∀ v, Tendsto (fun s => F s v) (𝓝[>] 0) (𝓝 (f v))) :
    ∃ A : H →L[ℂ] H, ∀ v, A v = f v := by
  obtain ⟨t,ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨C,hC⟩ := banach_steinhaus (g := F ∘ t) fun v => by
    obtain ⟨B,hB⟩ := ((h v).comp ht).norm.bddAbove_range
    exact ⟨B,fun n => hB (mem_range_self n)⟩
  exact ⟨ContinuousLinearMap.ofTendstoOfBoundedRange f (F ∘ t)
    (tendsto_pi_nhds.mpr fun v => (h v).comp ht)
    (isBounded_iff_forall_norm_le.mpr ⟨C,forall_mem_range.mpr hC⟩),fun _ => rfl⟩

variable (Φ : Heated U heat J) (hc : Clock U heat)

theorem field_after (h : J) {a : ℝ} (ha : 0 < a) :
    ∃ A : H →L[ℂ] H, ∀ v, A v = Φ.field hc h ⟨heat a v,hc.regular _ ha v⟩ :=
  strong_limit (fun s => Φ.op h s s ∘L heat a) _ fun v =>
    Φ.field_tendsto hc h ⟨heat a v,hc.regular _ ha v⟩

include hc in
theorem energy_after {a : ℝ} (ha : 0 < a) :
    ∃ A : H →L[ℂ] H, ∀ v, A v = energy U (heat a v) := by
  refine strong_limit (fun s => -(s⁻¹ • (heat (a+s) - heat a))) _ fun v => ?_
  have h := (heat_derivative hc ha v).tendsto_slope_zero_right.neg
  rw [neg_neg] at h
  exact h

omit [CompleteSpace H] in
private theorem right_span (hD : (Submodule.span ℂ D).topologicalClosure = ⊤)
    (A B : E →L[ℂ] H) (x y : H)
    (h : ∀ v ∈ D, ⟪x,A v⟫_ℂ = ⟪y,B v⟫_ℂ) :
    ∀ v, ⟪x,A v⟫_ℂ = ⟪y,B v⟫_ℂ := by
  let F := (innerSL ℂ x).comp A
  let G := (innerSL ℂ y).comp B
  have he : (Submodule.span ℂ D).topologicalClosure ≤
      LinearMap.eqLocus F.toLinearMap G.toLinearMap :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr h)
      (isClosed_eq F.continuous G.continuous)
  rw [hD] at he
  exact fun _ => he Submodule.mem_top

omit [CompleteSpace H] in
private theorem balance (hD : (Submodule.span ℂ D).topologicalClosure = ⊤)
    (A B F G : E →L[ℂ] H)
    (h : ∀ u ∈ D, ∀ v ∈ D, ⟪F u,B v⟫_ℂ = ⟪A u,G v⟫_ℂ) :
    ∀ u v, ⟪F u,B v⟫_ℂ = ⟪A u,G v⟫_ℂ := by
  intro u v
  have he : ∀ w ∈ D, ⟪B v,F w⟫_ℂ = ⟪G v,A w⟫_ℂ := by
    intro w hw
    simpa only [inner_conj_symm] using congrArg conj (right_span hD B G _ _ (h w hw) v)
  simpa only [inner_conj_symm] using congrArg conj (right_span hD F A _ _ he u)

include hc in
theorem responds_of_dense {X : H → H} (W : ℕ → ℕ → J)
    (L : E →L[ℂ] H) (hD : (Submodule.span ℂ D).topologicalClosure = ⊤)
    (hX : ∀ a > 0, ∃ A : E →L[ℂ] H, ∀ u, A u = X (heat a (L u)))
    (h : ∀ a (ha : 0 < a) b (hb : 0 < b) j, ∀ᶠ n in atTop,
      ∀ u ∈ D, ∀ v ∈ D,
        ⟪Φ.field hc (W n j) ⟨heat a (L u),hc.regular _ ha _⟩,X (heat b (L v))⟫_ℂ -
        ⟪X (heat a (L u)),Φ.field hc (W n j) ⟨heat b (L v),hc.regular _ hb _⟩⟫_ℂ =
        if j = 0 then ⟪energy U (heat a (L u)),X (heat b (L v))⟫_ℂ -
          ⟪X (heat a (L u)),energy U (heat b (L v))⟫_ℂ else 0) :
    Responds Φ hc W (range L) X := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ a ha b hb j
  obtain ⟨A,hA⟩ := hX a ha
  obtain ⟨B,hB⟩ := hX b hb
  obtain ⟨P,hP⟩ := energy_after hc ha
  obtain ⟨Q,hQ⟩ := energy_after hc hb
  apply tendsto_const_nhds.congr'
  filter_upwards [h a ha b hb j] with n hn
  obtain ⟨F,hF⟩ := field_after Φ hc (W n j) ha
  obtain ⟨G,hG⟩ := field_after Φ hc (W n j) hb
  symm
  by_cases hj : j = 0
  · simp only [ite_eq_left hj,← hA,← hB,← hF,← hG,← hP,← hQ] at hn ⊢
    apply sub_eq_sub_iff_sub_eq_sub.mpr
    have he := balance hD A B ((F-P).comp L) ((G-Q).comp L) (by
      intro x hx y hy
      simp only [ContinuousLinearMap.comp_apply,_root_.sub_apply,inner_sub_left,inner_sub_right]
      exact sub_eq_sub_iff_sub_eq_sub.mp (hn x hx y hy)) u v
    simpa only [ContinuousLinearMap.comp_apply,_root_.sub_apply,inner_sub_left,inner_sub_right] using he
  · simp only [ite_eq_right hj,← hA,← hB,← hF,← hG,sub_eq_zero] at hn ⊢
    exact balance hD A B (F.comp L) (G.comp L) hn u v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage
