module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Graph.Source

/-! Fixed physical endpoints after the sum over all bond lists.
All tests, including the two orders and the one-site indicators,
are evaluated on the same functional. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Graph

open Bridge Bridge.Switch Bridge.Orientation

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

structure Pairing (g : Bridge.Graph I E) (loc : I ↪ Site) (a b c d : I)
    (W : (Sample → ℝ) →ₗ[ℝ] ℝ) : Prop where
  mono : Monotone W
  total : W 1 = event g a b c d
  point : ∀ x : I, coefficient g (four a c x x) * coefficient g (four b d x x) ≤
      12 * W (visit (loc x)) ∧ W (visit (loc x)) ≤
        coefficient g (four a c x x) * coefficient g (four b d x x) / 2
  outside : ∀ {m : ℕ} (l : ℕ) (X : Fin m → I),
    ¬ Mark.eligible l (loc ∘ X) (Mark.endpoints loc a b c d) →
      W (chain l (loc ∘ X)) = 0
  ordered : ∀ {m : ℕ} (l : ℕ) (X : Fin m → I), Odd m → Function.Injective X →
    W (chain l (loc ∘ X)) ≤ 2 * 12^m *
      (coefficient g (source a c (List.ofFn X)) * coefficient g (source b d (List.ofFn X)))

theorem exists_pairing (g : Bridge.Graph I E) (loc : I ↪ Site) (a b c d : I) :
    ∃ W : (Sample → ℝ) →ₗ[ℝ] ℝ, Pairing g loc a b c d W := by
  obtain ⟨W,hw,ht,hm⟩ := integrate g loc (Mark.endpoints loc a b c d)
    (fixed a b c d loc) (event_mass g a b c d loc) (fixed_mono a b c d loc)
  have hchain {m : ℕ} (l : ℕ) (X : Fin m → I) :
      Mass g g.coupling (fun k => orient k (four a c b d) *
        Mark.functional loc a b c d k (chain l (loc ∘ X))) (W (chain l (loc ∘ X))) := by
    refine (hm (chain l (loc ∘ X))).congr fun k => ?_
    rw [fixed,LinearMap.smul_apply,smul_eq_mul]
    exact congrArg (_ * ·) (Mark.functional_congr loc a b c d k
      fun s he => Mark.representative_chain loc _ l X s he)
  refine ⟨W,hw,ht,?_,?_,?_⟩
  · intro x
    have hv : Mass g g.coupling (fun k => orient k (four a c b d) *
        Mark.functional loc a b c d k (visit (loc x))) (W (visit (loc x))) := by
      refine (hm (visit (loc x))).congr fun k => ?_
      rw [fixed,LinearMap.smul_apply,smul_eq_mul]
      exact congrArg (_ * ·) (congrArg (Mark.functional loc a b c d k)
        (funext (Mark.representative_visit loc _ x)))
    have hu := collect_mass g a b c d x
    constructor
    · refine hu.mono (hv.const_mul 12) g.nonneg fun k => ?_
      rw [mul_left_comm (12:ℝ)]
      exact mul_le_mul_of_nonneg_left (Mark.functional_visit loc a b c d k x).1
        (orient_nonneg _ _)
    · rw [div_eq_inv_mul]
      refine hv.mono (hu.const_mul 2⁻¹) g.nonneg fun k => ?_
      rw [mul_left_comm (2:ℝ)⁻¹]
      apply mul_le_mul_of_nonneg_left _ (orient_nonneg _ _)
      rw [← div_eq_inv_mul]
      exact (Mark.functional_visit loc a b c d k x).2
  · intro m l X hn
    exact (hchain l X).unique ((Mass.zero _ _).congr fun k => by
      rw [Mark.ineligible loc a b c d k hn,mul_zero])
  · intro m l X ho hx
    refine (hchain l X).mono ((turned_mass g a b c d (List.ofFn X)).const_mul _)
      g.nonneg fun k => ?_
    rw [mul_left_comm (2 * (12:ℝ)^m)]
    exact mul_le_mul_of_nonneg_left (Mark.functional_chain loc a b c d k l ho hx)
      (orient_nonneg _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Graph
