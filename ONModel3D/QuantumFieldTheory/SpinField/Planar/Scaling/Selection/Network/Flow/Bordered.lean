module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Border
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Operator.Banach

/-! The bordered system of a self-adjoint channel is invertible. Its border
consists of the readings of the eigenspace of value one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open scoped Ring InnerProductSpace

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype κ]
    {m : ℕ} {t : H →L[ℝ] H} {f : (κ → ℝ) →L[ℝ] H} {g : H →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {e : (Fin m → ℝ) →L[ℝ] H} {q : ℝ}

/-- The readings of the eigenspace through all chains of marked spheres. -/
def Channel.anchor (t : H →L[ℝ] H) (f : (κ → ℝ) →L[ℝ] H) (g : H →L[ℝ] κ → ℝ)
    (D : (κ → ℝ) →L[ℝ] κ → ℝ) (e : (Fin m → ℝ) →L[ℝ] H) : (Fin m → ℝ) →L[ℝ] κ → ℝ :=
  g.comp (((1 - Channel.rest t f g D)⁻¹ʳ).comp e)

/-- The homogeneous bordered system has only the trivial solution. -/
theorem Channel.bordered_trivial (h : Channel t f g D e q) {l : (κ → ℝ) →L[ℝ] Fin m → ℝ}
    (hl : Function.Injective (l.comp (g.comp e))) {x : κ → ℝ} {y : Fin m → ℝ}
    (h₁ : x - Channel.sum t f g D x + Channel.anchor t f g D e y = 0) (h₂ : l x = 0) :
    x = 0 ∧ y = 0 := by
  let G := (1 - Channel.rest t f g D)⁻¹ʳ
  let w := G (t (f (D x)) - e y)
  have hx : g w = x := by
    change g (G (t (f (D x)) - e y)) = x
    rw [map_sub,map_sub]
    change Channel.sum t f g D x - Channel.anchor t f g D e y = x
    rw [sub_eq_iff_eq_add,← sub_eq_zero,← neg_eq_zero,← h₁]
    abel
  have hw : w - Channel.rest t f g D w = t (f (D x)) - e y := h.inverse_apply _
  rw [← hx,Channel.split] at hw
  have hw' : w = t w - e y := sub_left_inj.mp (hw.trans (sub_right_comm _ _ _))
  have he : t (e y) = e y := congrArg (fun L : (Fin m → ℝ) →L[ℝ] H => L y) h.fixed
  have h₃ : ⟪e y,w⟫_ℝ = ⟪e y,w⟫_ℝ - ⟪e y,e y⟫_ℝ := by
    nth_rw 1 [hw']
    rw [inner_sub_right,← h.adjoint,he]
  have h₄ : ⟪e y,e y⟫_ℝ = 0 := by linarith only [h₃]
  have hy₀ : e y = 0 := inner_self_eq_zero.mp h₄
  have hy : y = 0 := h.injective (hy₀.trans (map_zero e).symm)
  rw [hy₀,sub_zero] at hw'
  obtain ⟨v,hv⟩ := h.exhaust w hw'.symm
  have hv₀ : v = 0 := hl (by
    change l (g (e v)) = l (g (e 0))
    rw [← hv,hx,h₂,map_zero,map_zero,map_zero])
  exact ⟨by rw [← hx,hv,hv₀,map_zero,map_zero],hy⟩

/-- An injective endomorphism of a finite dimensional space is invertible. -/
theorem unit_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : E →L[ℝ] E} (h : ∀ x, L x = 0 → x = 0) : IsUnit L := by
  have hE : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).mpr h
  have hs : Function.Surjective L := (LinearMap.injective_iff_surjective
    (f := (L : E →ₗ[ℝ] E))).mp hi
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi,hs⟩

variable [MeasurableSpace κ]

/-- The bordered matrix of the readings is invertible. -/
theorem Channel.border_unit (h : Channel t f g D e q) {n : Fin m → κ → ℝ}
    (hn : ∀ y : Fin m → ℝ, (∀ c, ∑ j, n c j * g (e y) j = 0) → y = 0)
    {x : Table.Map ((κ × κ) ⊕ (κ × Fin m))}
    (h₁ : ∀ i j, x (.inl (i,j)) = entry i j (Channel.sum t f g D))
    (h₂ : ∀ i c, x (.inr (i,c)) = entry i c (Channel.anchor t f g D e)) : IsUnit (border n x) := by
  classical
  refine unit_of_injective fun y hy => ?_
  let a : κ → ℝ := fun i => y (.inl i)
  let c : Fin m → ℝ := fun i => y (.inr i)
  let l : (κ → ℝ) →L[ℝ] Fin m → ℝ := ContinuousLinearMap.pi fun i =>
    ∑ j, n i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j
  have hlap (z : κ → ℝ) (i : Fin m) : l z i = ∑ j, n i j * z j := by
    change (∑ j, n i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j) z = _
    rw [_root_.sum_apply]
    rfl
  have hl : Function.Injective (l.comp (g.comp e)) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    refine hn z fun i => ?_
    rw [← hlap]
    exact congrFun hz i
  have ha : a - Channel.sum t f g D a + Channel.anchor t f g D e c = 0 := by
    funext i
    have h₃ := congrFun hy (.inl i)
    rw [border_upper] at h₃
    simp only [h₁,h₂] at h₃
    change a i - Channel.sum t f g D a i + Channel.anchor t f g D e c i = 0
    rw [apply_eq_sum,apply_eq_sum]
    exact h₃
  have hb : l a = 0 := by
    funext i
    have h₃ := congrFun hy (.inr i)
    rw [border_lower] at h₃
    rw [hlap]
    exact h₃
  obtain ⟨h₄,h₅⟩ := h.bordered_trivial hl ha hb
  funext i
  cases i with
  | inl i => exact congrFun h₄ i
  | inr i => exact congrFun h₅ i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
