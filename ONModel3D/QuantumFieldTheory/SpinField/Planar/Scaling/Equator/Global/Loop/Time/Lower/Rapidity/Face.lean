module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Rapidity.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Rapidity.Overlap

/-! Coordinate conventions for the four signed axial representations of one lattice table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Sharp.Rapidity

abbrev Chart := ℂ → ℂ → ℂ

/-- Reverse both axes when reading the pair in the reverse order. -/
def turn (e : Bool) (z : ℂ) : ℂ := if e then -z else z

@[simp] theorem turn_false (z : ℂ) : turn false z = z := rfl
@[simp] theorem turn_true (z : ℂ) : turn true z = -z := rfl

@[simp] theorem turn_turn (e : Bool) (z : ℂ) : turn e (turn e z) = z := by
  cases e <;> simp

theorem turn_comm (e d : Bool) (z : ℂ) : turn e (turn d z) = turn d (turn e z) := by
  cases e <;> cases d <;> rfl

/-- An entire chart with the single-coordinate spectral bound. -/
structure Face (s : ℝ) (F : Chart) : Prop where
  entire : ∀ z w : ℂ → ℂ, Differentiable ℂ z → Differentiable ℂ w →
    Differentiable ℂ (fun u => F (z u) (w u))
  bound : ∀ z w : ℂ, s*|w.im| ≤ z.re → ‖F z w‖ ≤ 1

/-- Each time order and each choice of time coordinate read the same integer displacements. -/
def Consistent (δ : ℝ) (N : ℕ) (F G : Bool → Chart) : Prop :=
  ∀ (e d : Bool) (m n : ℕ), N ≤ m → N ≤ n →
    ‖F e ((m:ℂ)/N) (turn e (turn d ((n:ℂ)/N))) -
      G d ((n:ℂ)/N) (turn e (turn d ((m:ℂ)/N)))‖ ≤ Real.exp (-δ*(N:ℝ))

theorem turn_entire (e : Bool) : Differentiable ℂ (turn e) := by
  cases e
  · exact differentiable_id
  · exact differentiable_id.neg

@[simp] theorem abs_turn_im (e : Bool) (z : ℂ) : |(turn e z).im| = |z.im| := by
  cases e <;> simp

open Filter

/-- Recover a common exponential rate for all four overlaps and all words. -/
theorem adjacent {s δ : ℝ} {K : Set (ℂ × ℂ)}
    (hs : 0 < s) (hδ : 0 < δ) (hk : IsCompact K)
    (hku : ∀ p ∈ K, shared s p.1 p.2) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop, ∀ F G : Bool → Chart,
      (∀ e, Face s (F e)) → (∀ d, Face s (G d)) → Consistent δ N F G →
      ∀ e d : Bool, ∀ p ∈ K,
        ‖F e p.1 (turn e (turn d p.2)) - G d p.2 (turn e (turn d p.1))‖ ≤
          Real.exp (-γ*(N:ℝ)) := by
  obtain ⟨γ,hγ,ha⟩ := overlap hs hδ hk hku
  refine ⟨γ,hγ,?_⟩
  filter_upwards [ha] with N hN F G hF hG h e d
  let T := fun z => turn e (turn d z)
  have hT : Differentiable ℂ T := (turn_entire e).comp (turn_entire d)
  refine hN (fun z w => F e z (T w) - G d w (T z)) ?_ ?_ ?_ (h e d)
  · intro w
    exact ((hF e).entire _ _ differentiable_id (differentiable_const _)).sub
      ((hG d).entire _ _ (differentiable_const _) hT)
  · intro z
    exact ((hF e).entire _ _ (differentiable_const _) hT).sub
      ((hG d).entire _ _ differentiable_id (differentiable_const _))
  · intro z w hp
    have hf := (hF e).bound z (T w) (by simpa only [T,abs_turn_im] using hp.1.le)
    have hg := (hG d).bound w (T z) (by simpa only [T,abs_turn_im] using hp.2.le)
    exact (norm_sub_le _ _).trans ((add_le_add hf hg).trans_eq one_add_one_eq_two)

end Sharp.Rapidity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
