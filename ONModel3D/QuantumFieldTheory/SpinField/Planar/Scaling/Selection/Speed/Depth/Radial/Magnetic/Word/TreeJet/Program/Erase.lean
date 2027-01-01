module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a wall, use the same closed coefficients on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Cut
open scoped Classical Topology

variable {A J κ α β : Type} [Fintype A] [Fintype J] [Fintype κ] {S : Finset Site}
    {k n : ℕ} {r δ η M K B c e : ℝ} {P : Program α β} {U V : Set Site}
    {Q : Model (↥S → A)} {f : α → (↥S → A) → Direction} {g : Slot α β → Direction}
    {T : Kernel (↥S → A) J} {X : (↥S → A) → Direction} {z : J → Direction}

structure Prediction (Q : Model (↥S → A)) (k : ℕ) (r : ℝ) (U : Set Site)
    (T : Kernel (↥S → A) J) (X : (↥S → A) → Direction) (z : J → Direction)
    (c e : ℝ) : Prop where
  link : Pair Q k r U X (report T z) c e
  bound : ∀ y, testNorm k r (z y) ≤ c

namespace Prediction

theorem mono (h : Prediction Q k r U T X z c e) (hu : U ⊆ V) (hc : c ≤ K) (he : e ≤ M) :
    Prediction Q k r V T X z K M :=
  ⟨h.link.mono hu hc he,fun y => (h.bound y).trans hc⟩

theorem advance {I : Type} [Fintype I] {R : Kernel (↥S → A) I} {u : I → Direction}
    (h : Prediction Q k r U R X u c e) (a : Passage Q k r δ η U T R)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (he : 0 ≤ η) :
    Prediction Q k r U T X (Q.predict T R k r δ u) (3*c) (e+η*c) :=
  ⟨h.link.passage a hδ hd he h.bound,
    fun y => Q.predict_bound T R hδ hd u h.bound y (a.positive y)⟩

end Prediction

namespace Prediction

theorem scale (h : Prediction Q k r U T X z c e) (v : Direction) :
    Prediction Q k r U T ((fun _ => v)*X) (fun y => v*z y)
      (testNorm k r v*c) (testNorm k r v*e) := by
  have hs : report T (fun y => v*z y) = (fun _ => v) * report T z := by
    funext x
    simp only [report,Pi.mul_apply,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm ..
  refine ⟨?_,fun y => (map_mul_le_mul _ _ _).trans
    (mul_le_mul_of_nonneg_left (h.bound y) (apply_nonneg ..))⟩
  rw [hs]
  exact h.link.scale v

theorem sum {F : κ → (↥S → A) → Direction} {p : κ → J → Direction} {b d : κ → ℝ}
    (h : ∀ i, Prediction Q k r U T (F i) (p i) (b i) (d i)) :
    Prediction Q k r U T (∑ i, F i) (fun y => ∑ i, p i y) (∑ i, b i) (∑ i, d i) := by
  have he : report T (fun y => ∑ i, p i y) = ∑ i, report T (p i) := by
    funext x
    simp only [report,Finset.sum_apply,mul_sum]
    rw [sum_comm]
  refine ⟨?_,fun y => (map_sum_le_sum ..).trans (sum_le_sum fun i _ => (h i).bound y)⟩
  rw [he]
  exact Pair.sum univ fun i _ => (h i).link

theorem sub {Y : (↥S → A) → Direction} {z' : J → Direction}
    (h : Prediction Q k r U T X z c e) (a : Prediction Q k r U T Y z' K M) :
    Prediction Q k r U T (X-Y) (fun y => z y-z' y) (c+K) (e+M) := by
  have he : report T (fun y => z y-z' y) = report T z - report T z' := by
    funext x
    simp only [report,Pi.sub_apply,mul_sub,sum_sub_distrib]
  refine ⟨?_,fun y => (map_sub_le_add _ _ _).trans (add_le_add (h.bound y) (a.bound y))⟩
  rw [he]
  exact h.link.sub a.link

end Prediction

def swept (g : Slot α β → Direction) (W : Wall α β κ) (P : Program α β)
    (z : J → Direction) (p : κ → J → Direction) (y : J) :=
  z y - ∑ i, contraction g W P i * p i y

theorem erase_price {W : Wall α β κ} {p : κ → J → Direction}
    (h : Prediction Q k r U T (display f g P) z (3*B^n) (η*n*B^n + η*B^n))
    (hi : ∀ i, Prediction Q k r U T (display f g (W.inside i)) (p i) K (η*K))
    (hc : ∀ i, testNorm k r (contraction g W P i) ≤ K*B^n)
    (hB : 3+Fintype.card κ*K^2 ≤ B) (hK : 0 ≤ K) (he : 0 ≤ η) :
    Prediction Q k r U T (display f g (W.erase P)) (swept g W P z p)
      (B^(n+1)) (η*((n+1:ℕ):ℝ)*B^(n+1)) := by
  have hb : 0 ≤ B := le_trans (by positivity) hB
  have hn := pow_nonneg hb n
  have ha := mul_le_mul_of_nonneg_right hB hn
  have hi' (i : κ) := ((hi i).scale (contraction g W P i)).mono
    (Set.Subset.refl _) (mul_le_mul_of_nonneg_right (hc i) hK)
    (mul_le_mul_of_nonneg_right (hc i) (mul_nonneg he hK))
  rw [display_erase]
  refine (h.sub (Prediction.sum hi')).mono (Set.Subset.refl _) ?_ ?_
  · rw [sum_const,card_univ,nsmul_eq_mul,pow_succ]
    linarith only [ha]
  rw [sum_const,card_univ,nsmul_eq_mul,pow_succ,Nat.cast_add,Nat.cast_one]
  have h₀ : 1 ≤ B := by
    linarith only [hB,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card κ)) (sq_nonneg K)]
  linarith only [mul_le_mul_of_nonneg_left ha he,
    mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ η*n*B^n),mul_nonneg he hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
