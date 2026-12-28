module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Pairing

/-! The translated inversion chart for mixed words in the open unit ball.
The origin is allowed on the interior side of the pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux.Plane

open QFTInfra.CFT ScalarStressKernel Insertion.Radial Stress.Geometry

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n m : ℕ}
    {x : Config 2 n} {y : Config 2 m}

def Inside (y : Config 2 m) : Prop := Function.Injective y ∧ ∀ i, radius (y i) < 1

theorem Inside.positive (hy : Inside y) : Positive (chart ∘ y) :=
  ⟨chart_injective.comp hy.1, fun i => chart_positive (hy.2 i)⟩

theorem Inside.joint (hy : Inside y) (hx : Good x) :
    Function.Injective (Fin.append (inversion ∘ x) y) := by
  let a := hx.word (fun _ => 0)
  exact Fin.append_injective_iff.mpr ⟨inv_injective.comp hx.1, hy.1,
    fun i j h => ((hy.2 j).trans (a.outside i)).ne (congrArg radius h.symm)⟩

theorem Inside.off_pole (hy : Inside y) (hx : Good x) :
    ∀ i, Fin.append (inversion ∘ x) y i + axisTime ≠ 0 := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact shift_ne ((hx.word (fun _ => 0)).outside i).ne'
  | right i =>
    rw [Fin.append_right]
    exact shift_ne (hy.2 i).ne

def chartLabels (l : Fin m → Fin 2 ⊕ Tensor) (y : Config 2 m) : Fin m → Fin 2 ⊕ Tensor :=
  fun i => transform (reflection (y i + axisTime)) (l i)

def chartScale (Δ : ℝ) (l : Fin m → Fin 2 ⊕ Tensor) (y : Config 2 m) : ℝ :=
  ∏ i, radius (y i + axisTime) ^ (2 * dimension (fun _ => Δ) (l i))

theorem Inside.scale_pos (hy : Inside y) (Δ : ℝ) (l : Fin m → Fin 2 ⊕ Tensor) :
    0 < chartScale Δ l y :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (radius_pos (shift_ne (hy.2 i).ne)) _

theorem shift_mixed (hg : G.IsConformal (fun _ => Δ))
    (l : Fin m → Fin 2 ⊕ Tensor) (hy : Function.Injective y) (v : Point 2) :
    G m l (fun i => y i + v) = G m l y := by
  have he : transform (1 : Tensor) ∘ l = l := by
    funext i
    rw [Function.comp_apply]
    cases l i <;> simp [transform]
  simpa only [he, Matrix.one_mulVec, one_smul, Real.one_rpow, one_mul] using
    (hg.primary m l y hy).1 1 v 1 (by simp) one_pos

theorem chart_mixed (hg : G.IsConformal (fun _ => Δ))
    (l : Fin m → Fin 2 ⊕ Tensor) (hy : Function.Injective y)
    (hn : ∀ i, y i + axisTime ≠ 0) :
    G m (chartLabels l y) (chart ∘ y) = chartScale Δ l y * G m l y := by
  have hi : Function.Injective (fun i => y i + axisTime) :=
    fun _ _ h => hy (add_right_cancel h)
  have h := shift_mixed hg (chartLabels l y) (Insertion.Radial.inv_injective.comp hi)
    (-((1/2:ℝ) • axisTime))
  have he := (hg.primary m l _ hi).2 hn
  rw [shift_mixed hg l hy] at he
  exact h.trans he

private theorem labels_append (l : Fin m → Fin 2 ⊕ Tensor) (r : Fin n → Fin 2) :
    chartLabels (Fin.append (.inl ∘ r) l) (Fin.append (inversion ∘ x) y) =
      Fin.append (.inl ∘ r) (chartLabels l y) := by
  funext i
  cases i using Fin.addCases <;> simp [chartLabels, transform]

private theorem scale_append (hx : Good x)
    (l : Fin m → Fin 2 ⊕ Tensor) (r : Fin n → Fin 2) (Δ : ℝ) :
    chartScale Δ (Fin.append (.inl ∘ r) l) (Fin.append (inversion ∘ x) y) =
      ((hx.word r).poleScale Δ / (hx.word r).scale Δ) * chartScale Δ l y := by
  rw [chartScale, Fin.prod_univ_add, ← (hx.word r).poleScale_outer Δ]
  simp only [Fin.append_left, Fin.append_right, chartScale, dimension, Function.comp_apply]
  rfl

private theorem mixed_reflected (hg : G.IsConformal (fun _ => Δ))
    (l : Fin m → Fin 2 ⊕ Tensor) (hy : Inside y) (r : Fin n → Fin 2) (hx : Good x) :
    reflectedPairing G (hx.word r).positive (hy.positive.word (chartLabels l y)) =
      ((hx.word r).poleScale Δ / (hx.word r).scale Δ * chartScale Δ l y) *
      G (n+m) (Fin.append (.inl ∘ r) l) (Fin.append (inversion ∘ x) y) := by
  have h := chart_mixed hg (Fin.append (.inl ∘ r) l) (hy.joint hx) (hy.off_pole hx)
  have he : (fun i => (QFTInfra.CFT.reflection (axis (0 : Axis 2))).mulVec (chart (x i))) =
      chart ∘ (inversion ∘ x) :=
    funext fun i => (chart_mirror (hx.2.1 i) (hx.2.2 i)).symm
  rw [labels_append, scale_append hx, map_append] at h
  unfold reflectedPairing
  dsimp only [Good.word, Word.positive, Positive.word, Function.comp_apply]
  rw [he]
  exact h

/-- The projected state of a mixed word in the open ball. -/
def localState (hg : G.IsConformal (fun _ => Δ))
    (l : Fin m → Fin 2 ⊕ Tensor) (y : Config 2 m) : Insertion.Radial.Space G Δ :=
  project hg ((chartScale Δ l y)⁻¹ • positiveState G Δ (chartLabels l y) (chart ∘ y))

theorem inner_localState (hg : G.IsConformal (fun _ => Δ))
    (l : Fin m → Fin 2 ⊕ Tensor) (hy : Inside y) (r : Fin n → Fin 2) (hx : Good x) :
    ⟪localState hg l y, state G Δ r x⟫_ℝ =
      radialFactor Δ x *
        G (n+m) (Fin.append (.inl ∘ r) l) (Fin.append (inversion ∘ x) y) := by
  rw [localState, inner_project hg _ r hx, positiveState_eq _ _ _ hy.positive,
    real_inner_comm, chartKet, real_inner_smul_left, real_inner_smul_right, inner_ket hg,
    mixed_reflected hg l hy r hx]
  have h₁ := ((hx.word r).poleScale_pos Δ).ne'
  have h₂ := ((hx.word r).scale_pos Δ).ne'
  have h₃ := (hy.scale_pos Δ l).ne'
  rw [show radialFactor Δ x = ((hx.word r).scale Δ)⁻¹ from rfl]
  field_simp

end WardFlux.Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
