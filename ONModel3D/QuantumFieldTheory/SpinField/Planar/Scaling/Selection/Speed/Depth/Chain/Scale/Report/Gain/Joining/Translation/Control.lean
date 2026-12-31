module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Removal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform comparison after removing any subset of a growing box at the original normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset

variable {A : Type} [Fintype A] {V S : Finset Site} {p k r : ℕ} {B η P : ℝ}

private theorem sum_le_price (C : ℝ) (g : ℕ → A → ℝ)
    (h : ∀ l < r, ∀ a, |g l a| ≤ C) :
    |∑ l ∈ range r, ∑ a, g l a| ≤ (r:ℝ)*Fintype.card A*C := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (fun l hl => (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun a _ => h l (mem_range.mp hl) a))).trans_eq ?_
  simp only [sum_const,card_univ,card_range,nsmul_eq_mul,mul_assoc]

private theorem control (hB : 1 ≤ B) (hP : 0 ≤ P) (hr : r ≤ k)
    (f : Finset Site → ℝ) (hb : |f ∅| ≤ P)
    (h : ∀ U ⊆ V, ∀ x ∈ V, x ∉ U → ∃ g : ℕ → A → ℝ,
      f U - f (insert x U) = ∑ l ∈ range r, ∑ a, g l a ∧
        ∀ l < r, ∀ a, |g l a| ≤ 2*B*P*(gain V k A B)^l)
    (hs : S ⊆ V) : |f S| ≤ P*(gain V k A B)^r := by
  let G := gain V k A B
  have hg : 1 ≤ G := gain_one V k hB
  have hp : 0 ≤ G := zero_le_one.trans hg
  have hB' : 0 ≤ B := zero_le_one.trans hB
  let C := 2*B*P*G^(r-1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hstep : ∀ U ⊆ V, ∀ x ∈ V, x ∉ U →
      |f U - f (insert x U)| ≤ (r:ℝ)*Fintype.card A*C := by
    intro U hU x hx hx'
    obtain ⟨g,he,hg'⟩ := h U hU x hx hx'
    rw [he]
    exact sum_le_price _ _ fun l hl a => (hg' l hl a).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg (by omega : l ≤ r-1)) (by positivity))
  have h₁ := (abs_sub_le (f S) (f ∅) 0)
  rw [sub_zero,sub_zero] at h₁
  refine (h₁.trans (add_le_add (peel f hstep hs) hb)).trans ?_
  cases r with
  | zero => simp
  | succ n =>
    have hx : (S.card:ℝ) ≤ V.card := by exact_mod_cast card_le_card hs
    have hy : ((n+1:ℕ):ℝ) ≤ k := by exact_mod_cast hr
    have hy' := mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (Fintype.card A) : (0:ℝ) ≤ _)
    calc
      _ ≤ (V.card:ℝ) * ((k:ℝ)*Fintype.card A*C) + P*G^n := by
        exact add_le_add (mul_le_mul hx (mul_le_mul_of_nonneg_right hy' hC) (by positivity)
          (by positivity)) (le_mul_of_one_le_right hP (one_le_pow₀ hg))
      _ = _ := by
        change _ = P * G ^ (n+1)
        unfold C
        rw [Nat.add_sub_cancel]
        rw [pow_succ]
        conv_rhs => rhs; rhs; unfold G gain
        ring

variable {X Y : Removal A} {W : Series A}

/-- Compare translated and untranslated finite experiments at an arbitrary
stage of deleting the same positions. -/
theorem Match.compare_removed (h : Match X Y W V p k B η) (hr : r ≤ k)
    {f : Test A} (hf : Fits V p r f) (hs : S ⊆ V) :
    |Y.read S r f| ≤ B * (gain V k A B)^r ∧
      |X.read S r f - Y.read S r f - W r f| ≤ η * (gain V k A B)^r := by
  induction r using Nat.strong_induction_on generalizing f S with
  | ind r ih =>
    have hB : 0 ≤ B := zero_le_one.trans h.price
    have hη := h.error
    have hG := zero_le_one.trans (gain_one (A := A) V k h.price)
    have hf₀ := hf
    obtain ⟨U,_,_,hu⟩ := hf₀
    constructor
    · refine control h.price hB hr (fun S => Y.read S r f) (h.base r hr hf) ?_ hs
      intro S hs x hx hx'
      refine ⟨fun l a => Y.weight x (r-l) a * Y.read (insert x S) l (pin x a f),?_,?_⟩
      · rw [Y.restore S x hx' r hu,add_sub_cancel_left]
      · intro l hl a
        have hi := (ih l hl (by omega) (hf.pin hx hl a) (insert_subset hx hs)).1
        rw [abs_mul]
        refine (mul_le_mul (h.bound x hx (r-l) (by omega) (by omega) a).2 hi (abs_nonneg _) hB).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith : B ≤ 2*B) hB) (by positivity)
    · refine control h.price hη hr (fun S => X.read S r f - Y.read S r f - W r f)
        (h.compare r hr hf) ?_ hs
      intro S hs x hx hx'
      refine ⟨fun l a => X.weight x (r-l) a * X.read (insert x S) l (pin x a f) -
          Y.weight x (r-l) a * Y.read (insert x S) l (pin x a f),?_,?_⟩
      · rw [X.restore S x hx' r hu,Y.restore S x hx' r hu]
        simp only [sum_sub_distrib]
        ring
      · intro l hl a
        have hfa := hf.pin hx hl a
        obtain ⟨hy,hd⟩ := ih l hl (by omega) hfa (insert_subset hx hs)
        rw [h.lower l (by omega) hfa,sub_zero] at hd
        have hm := (h.bound x hx (r-l) (by omega) (by omega) a).1
        have hn := h.close x hx (r-l) (by omega) (by omega) a
        have id (u v a b : ℝ) : u*a-v*b = u*(a-b)+(u-v)*b := by ring
        dsimp only
        rw [id]
        refine (abs_add_le ..).trans ?_
        rw [abs_mul,abs_mul]
        exact (add_le_add (mul_le_mul hm hd (abs_nonneg _) hB)
          (mul_le_mul hn hy (abs_nonneg _) hη)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
