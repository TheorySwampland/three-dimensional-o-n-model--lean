module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Graph

/-! A marked event on an arbitrary finite ferromagnetic graph.
After expansion, every interaction used by a term must be open in
its own colour. A component label then certifies the separation
needed by the finite routing lemma. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Finset NonGaussian.Bridge

abbrev Bit (E : Type) := E × Fin 2

variable {I J V E : Type} (g : NonGaussian.Bridge.Graph V E)

def interaction (z : Config V) (a : Bit E) :=
  g.coupling a.1 * (coord a.2 (z (g.left a.1)) * coord a.2 (z (g.right a.1)))

theorem continuous_interaction (a : Bit E) : Continuous (fun z => interaction g z a) :=
  continuous_const.mul (((coord_cont a.2).comp (continuous_apply (g.left a.1))).mul
    ((coord_cont a.2).comp (continuous_apply (g.right a.1))))

def Safe (d : I → Fin 2) (p q : I → V) (w : Bit E → Bool) : Prop :=
  ∃ L : Fin 2 → V → Option I,
    (∀ i, L (d i) (p i) = some i ∧ L (d i) (q i) = some i) ∧
    ∀ e c, w (e,c) = true → L c (g.left e) = L c (g.right e)

variable [Fintype I] [Fintype J]

def lift (e : J → E) (f : J → Fin 2) : J → Bit E := fun j => (e j, f j)

theorem allowed [Fintype E] [DecidableEq E] {d : I → Fin 2} {p q : I → V} {w : Bit E → Bool} (hw : Safe g d p q w)
    {e : J → E} {f : J → Fin 2} {z : Config V}
    (hn : Coin.assign (lift e f) (interaction g z) w ≠ 0) :
    Allowed d p q (g.left ∘ e) (g.right ∘ e) f := by
  obtain ⟨L, hL, he⟩ := hw
  refine ⟨fun c x => (L c x).map (Sum.inl : I → I ⊕ J), ?_⟩
  rintro (i | j) _
  · simp [hL i]
  · have hh := he (e j) (f j) (Coin.assign_open hn j)
    simp [marking, hh]

def jointWord (d : I → Fin 2) (p q : I → V) (e : J → E) (f : J → Fin 2) :=
  realWord (Sum.elim d f) (Sum.elim p (g.left ∘ e)) (Sum.elim q (g.right ∘ e))

theorem jointWord_eq (d : I → Fin 2) (p q : I → V) (e : J → E) (f : J → Fin 2)
    (z : Config V) :
    jointWord g d p q e f z =
      realWord d p q z * realWord f (g.left ∘ e) (g.right ∘ e) z := by
  rw [jointWord, realWord, Fintype.prod_sum_type]
  rfl

omit [Fintype J] in
theorem source_real (d : I → Fin 2) (p q : I → V) (z : Config V) :
    source false d p q z = (realWord d p q z : ℂ) := word_cast d p q z

theorem source_mean [Fintype V] (d : I → Fin 2) (p q : I → V) (e : J → E)
    (f : J → Fin 2) (m : Bool) :
    mean (source m d p q * chain false (g.left ∘ e) (g.right ∘ e) f) =
      ∫ z, (source m d p q z).re * realWord f (g.left ∘ e) (g.right ∘ e) z ∂XY.product V := by
  rw [mean_eq]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [ContinuousMap.mul_apply, chain, word_cast, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

omit [Fintype I] in
theorem interaction_prod (e : J → E) (f : J → Fin 2) (z : Config V) :
    (∏ i, interaction g z (lift e f i)) =
      (∏ i, g.coupling (e i)) * realWord f (g.left ∘ e) (g.right ∘ e) z := by
  unfold interaction lift realWord
  rw [Finset.prod_mul_distrib]
  rfl

variable [Fintype V] [Fintype E] [DecidableEq E]

theorem assigned_nonneg (d : I → Fin 2) (p q : I → V) (e : J → E) (f : J → Fin 2)
    (w : Bit E → Bool) :
    0 ≤ ∫ z, Coin.assign (lift e f) (interaction g z) w * jointWord g d p q e f z
      ∂XY.product V := by
  refine weighted_nonneg _ _ _ _ (fun _ => Coin.assign_nonneg ..) ?_
  intro z z' he
  apply Coin.assign_congr
  intro a
  simp only [interaction, abs_mul, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
