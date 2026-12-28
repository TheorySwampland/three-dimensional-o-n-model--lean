module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

/-! Pass from fixed-degree operator estimates to directional
refinement, without a uniform high-degree operator estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight

open Asymptotics Real Filter Finset

variable {Ω ι E T R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {X : Space Ω T R} {l : Filter ι} {a A : ι → ℝ} {n : ι → ℕ} {y : ι → E}
    {raw : ι → FormalMultilinearSeries ℝ E T} {Z : ι → T}
    {F : ι → ℕ → FormalMultilinearSeries ℝ E T} {i : ℕ}

theorem diagonal {x : E} (hx : ‖x‖ ≤ 1) (p q : Coeff E T i) :
    ‖p (fun _ => x) - q (fun _ => x)‖ ≤ ‖p - q‖ := by
  have h : ‖(p-q) (fun _ => x)‖ ≤ ‖p-q‖ * ‖x‖ ^ i := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using (p-q).le_opNorm (fun _ => x)
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx))

theorem directional_adjacent {v : ℕ → ι → Coeff E T i} {z : ι → Coeff E T i}
    (h : Adjacent l a v z) (hy : ∀ᶠ s in l, ‖y s‖ ≤ 1) :
    Adjacent l a (fun D s => v D s (fun _ => y s)) (fun s => z s (fun _ => y s)) := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with D hd
  obtain ⟨K,hK,hf⟩ := hd
  refine ⟨K,hK,?_⟩
  filter_upwards [hy,hf] with s hs hu
  obtain ⟨m,hm,P,hP,h₀,h₁⟩ := hu
  exact ⟨m,hm,fun j => P j (fun _ => y s), congrArg (fun u : Coeff E T i => u (fun _ => y s)) hP,
    (diagonal hs _ _).trans h₀, fun j hj => (diagonal hs _ _).trans (h₁ j hj)⟩

/-- In the moving direction no separate coarse bound on the high
operator coefficients is needed. The opened words give the missing
finite radius bounds after insertion of y. -/
theorem directional (ha : PositiveScale l a) (hr : Room l a A n)
    (hy : ∀ᶠ s in l, ‖y s‖ ≤ 1)
    (hs : Decay l X Z)
    (hf : ∀ j, Level l (X.degree E j) A n (fun s => raw s j) (fun s d => F s d j))
    (hd : Graph.Decomposition l y a Z (X.cut a) (X.layer a F)) :
    Graph.Directional l y a raw Z (X.cut a) (X.layer a F) := by
  have hz := fun j => (hf j).decay hr
  refine hd.directional ha (bounded_coeff hz) (X.continuous l a) (hs.reserve a)
    (fun j => ?_) (fun B j => directional_adjacent ((hf j).adjacent hr ha B) hy)
  obtain ⟨c,hc,he⟩ := exterior_coeff hz a j
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with B hb
  refine IsBigO.trans (g := fun s => restrict (X.cut a B) raw s j - raw s j) ?_ hb
  apply IsBigO.of_bound'
  filter_upwards [hy] with s hu
  exact diagonal hu (restrict (X.cut a B) raw s j) (raw s j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight
