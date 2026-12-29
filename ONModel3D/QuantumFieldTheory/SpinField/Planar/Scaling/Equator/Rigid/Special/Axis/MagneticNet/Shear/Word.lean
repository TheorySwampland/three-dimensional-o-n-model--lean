module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Swap.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Frame
import Mathlib.Tactic.Ring

/-! Null shears are finite compositions of boosts along the two spatial axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear

open Set UniqueCFT.Geometry.Wedge

abbrev Step := Bool × {r : ℝ // 0 < r}

def action (s : Step) (p : Point) : Point :=
  if s.1 then Swap.exchange (boost s.2.val (Swap.exchange p)) else boost s.2.val p

def word (w : List Step) (p : Point) : Point :=
  w.foldr (fun s y => action s y) p

@[simp] theorem word_nil (p : Point) : word [] p = p := rfl

@[simp] theorem word_cons (s : Step) (w : List Step) (p : Point) :
    word (s :: w) p = action s (word w p) := rfl

theorem word_append (u v : List Step) (p : Point) :
    word (u ++ v) p = word u (word v p) := by
  rw [word, List.foldr_append]
  rfl

theorem action_open (s : Step) {U : Set Point} (ho : IsOpen U) : IsOpen (action s '' U) := by
  obtain ⟨flag, r⟩ := s
  cases flag
  · exact Turn.isOpen_boost_image r.property ho
  · change IsOpen ((fun p => Swap.exchange (boost r.val (Swap.exchange p))) '' U)
    simpa only [image_image] using
      Swap.isOpen_exchange (Turn.isOpen_boost_image r.property (Swap.isOpen_exchange ho))

theorem word_open (w : List Step) {U : Set Point} (ho : IsOpen U) : IsOpen (word w '' U) := by
  induction w with
  | nil =>
    change IsOpen ((fun p : Point => p) '' U)
    simpa only [image_id'] using ho
  | cons s w hw =>
    change IsOpen ((fun p => action s (word w p)) '' U)
    simpa only [image_image] using action_open s hw

private def positiveWord : List Step :=
  [(true, ⟨4, by norm_num⟩), (false, ⟨5 / 9, by norm_num⟩),
    (true, ⟨1 / 2, by norm_num⟩), (false, ⟨5 / 2, by norm_num⟩)]

private theorem positiveWord_apply (p : Point) : word positiveWord p = weylMove 0 (7 / 15) p := by
  ext <;> norm_num [positiveWord, action, Swap.exchange_apply, boost, weylMove, nullMove] <;> ring

private def negativeWord : List Step :=
  [(false, ⟨2 / 5, by norm_num⟩), (true, ⟨2, by norm_num⟩),
    (false, ⟨9 / 5, by norm_num⟩), (true, ⟨1 / 4, by norm_num⟩)]

private theorem negativeWord_apply (p : Point) : word negativeWord p = weylMove 0 (-(7 / 15)) p := by
  ext <;> norm_num [negativeWord, action, Swap.exchange_apply, boost, weylMove, nullMove] <;> ring

private theorem scaled_word {w : List Step} {b : ℝ} (hw : ∀ p, word w p = weylMove 0 b p)
    {s : ℝ} (hs : 0 < s) : ∃ u : List Step, ∀ p, word u p = weylMove 0 (s * b) p := by
  let v : Step := (false, ⟨s, hs⟩)
  let z : Step := (false, ⟨s⁻¹, inv_pos.mpr hs⟩)
  refine ⟨v :: (w ++ [z]), fun p => ?_⟩
  rw [word_cons, word_append, hw]
  change boost s (weylMove 0 b (boost s⁻¹ p)) = _
  rw [boost_weyl hs]
  have hp : boost s (boost s⁻¹ p) = p := by
    simpa only [inv_inv] using boost_inv (inv_pos.mpr hs) p
  rw [hp]

theorem exists_word (b : ℝ) : ∃ w : List Step, ∀ p, word w p = weylMove 0 b p := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hn : (-(7 / 15) : ℝ) < 0 := by norm_num
    have he := scaled_word negativeWord_apply (div_pos_of_neg_of_neg hb hn)
    rwa [div_mul_cancel₀ b (ne_of_lt hn)] at he
  · exact ⟨[], fun p => by simp [weylMove, nullMove]⟩
  · have hp : (0 : ℝ) < 7 / 15 := by norm_num
    have he := scaled_word positiveWord_apply (div_pos hb hp)
    rwa [div_mul_cancel₀ b (ne_of_gt hp)] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear
end
