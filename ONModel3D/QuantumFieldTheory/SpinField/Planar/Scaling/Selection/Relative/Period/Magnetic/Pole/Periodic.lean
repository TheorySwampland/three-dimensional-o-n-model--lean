module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Feedback

/-! A periodic row of a lifted solution lies on a periodic orbit. Injectivity of time evolution on the cubic eigenspace collapses it to one fixed column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


variable {H K W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K}
    {e : W →L[ℝ] H} {q : ℝ} {p : ℕ}

open Network.Flow.Channel (rest coefficient)

local notation "R" => rest t f g D
local notation "B" => t.comp (f.comp D)


namespace Lifted

variable [CompleteSpace H] {y : ℕ → K} {z : ℕ → H}
    (h : Lifted t f g D y z) (hc : Channel t f g D e q) (hp : p ≠ 0)
include h hc hp

theorem periodic_orbit (hy : ∀ n, y (n+p) = y n) :
    ∃ x : ℕ → H, (∀ n, x (n+p) = x n) ∧ Near x z ∧
      (∀ n, x (n+1) = t (x n)) ∧ ∀ n, g (x n) = y n := by
  have hu : IsUnit (1 - R^p) := isUnit_one_sub_of_norm_lt_one
    ((norm_pow_le' _ (Nat.pos_of_ne_zero hp)).trans_lt
      (pow_lt_one₀ (norm_nonneg _) (hc.contract.trans_lt hc.small) hp))
  let V := (1 - R^p)⁻¹ʳ
  have hv (w : H) : V w - V ((R^p) w) = w := by
    rw [← map_sub]
    exact congrArg (fun L : H →L[ℝ] H => L w) (Ring.inverse_mul_cancel _ hu)
  let x := fun n => z n + V (delta p z n)
  have he (n) : x (n+p) = x n := by
    dsimp only [x]
    have hl := hv (delta p z n)
    rw [h.lag hy n p]
    rw [show V (delta p z n) = delta p z n + V ((R^p) (delta p z n)) from sub_eq_iff_eq_add.mp hl]
    unfold delta
    abel
  have hx : Near x z := by
    have hz := (V.continuous.tendsto _).comp (h.small_lag hc hy)
    rw [map_zero] at hz
    unfold Near
    exact hz.congr fun n => (add_sub_cancel_left (z n) _).symm
  refine ⟨x,he,hx,?_,((hx.map g).trans h.reads).periodic hp (fun n => congrArg g (he n)) hy⟩
  exact ((hx.shift 1).trans (h.follows.trans (hx.symm.map t))).periodic hp
    (fun n => by rw [show n+p+1 = n+1+p by omega,he])
    (fun n => congrArg t (he n))

theorem periodic (ht : ∀ x, (t^p) x = x → t x = x) (hy : ∀ n, y (n+p) = y n) :
    ∃ x, t x = x ∧ Tendsto z atTop (𝓝 x) ∧ ∀ n, y n = g x := by
  obtain ⟨x,he,hx,hs,hg⟩ := h.periodic_orbit hc hp hy
  have ho (n) : (t^n) (x 0) = x n := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',hs]
      exact congrArg t ih
  have ht₀ := ht (x 0) ((ho p).trans (by simpa only [zero_add] using he 0))
  have heq (n) : x n = x 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hs,ih,ht₀]
  refine ⟨x 0,ht₀,hx.symm.limit (tendsto_const_nhds.congr (fun n => (heq n).symm)),fun n => ?_⟩
  rw [← hg,heq]

end Lifted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
