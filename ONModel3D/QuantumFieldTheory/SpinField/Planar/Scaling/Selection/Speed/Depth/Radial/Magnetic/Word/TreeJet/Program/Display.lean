module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Scheme
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Leave only the open word unevaluated. The ordinary scalar factors and inverse matrices remain fixed throughout the projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Cut
open scoped Classical Topology

variable {α β Ω ι κ : Type} [Fintype ι] [Fintype κ]
    {k n : ℕ} {r δ η M K D : ℝ} {P : Program α β}
    (f : α → Ω → Direction) (g : Slot α β → Direction)

def display (P : Program α β) (x : Ω) :=
  P.value C (fun a => f a x) g

theorem display_word (w : Multiset α) :
    display f g (.word w) = (w.map f).prod := by
  funext x
  rw [display,Program.value_word]
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,ih]
    rfl

theorem display_mul (P R : Program α β) :
    display f g (P.mul R) = display f g P * display f g R :=
  funext fun x => Program.value_mul C (fun a => f a x) g P R

theorem display_combine (w : ι → ℝ) (P : ι → Program α β) :
    display f g (Program.combine w P) =
      ∑ i, (fun _ => C (w i)) * display f g (P i) := by
  funext x
  rw [display,Program.value_combine,Finset.sum_apply]
  rfl

theorem display_merge {s : Network.Diagram.Shape} (D : Finset (Network.Diagram.Branch s))
    (P : Network.Diagram.Branch s → Program α β) :
    display f g (Scheme.merge D P) = ∏ i ∈ D, display f g (P i) := by
  funext x
  rw [display,Scheme.value_merge,Finset.prod_apply]
  rfl

def contraction (W : Wall α β κ) (P : Program α β) (i : κ) :=
  ∑ l, g (.inr (W.key i l)) * Program.finish C g ((W.outside l).mul P)

theorem display_erase (W : Wall α β κ) (P : Program α β) :
    display f g (W.erase P) = display f g P -
      ∑ i, (fun _ => contraction g W P i) * display f g (W.inside i) := by
  funext x
  rw [display,Wall.value_erase,Pi.sub_apply,Finset.sum_apply]
  exact congrArg (_ - ·) (sum_congr rfl fun i _ => mul_comm _ _)

variable [Fintype Ω] (Q : Model Ω)

theorem law_display (P : Program α β) :
    Q.law (display f g P) =
      ∑ i, C (P.weight i) * Q.law (((P.free i).map f).prod) * ((P.done i).map g).prod := by
  simp only [Model.law,display,Program.value,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  have he := congrFun (display_word f g (P.free i)) x
  rw [display,Program.value_word] at he
  rw [he]
  ring

theorem done_price (w : Multiset (Slot α β)) (hK : 1 ≤ K)
    (hw : ∀ z ∈ w, testNorm k r (g z) ≤ K^Cut.length z) :
    testNorm k r (w.map g).prod ≤ K^(w.map Cut.length).sum := by
  induction w using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero,Multiset.prod_zero,Multiset.sum_zero,pow_zero,test_one,le_refl]
  | cons z w ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons,pow_add]
    exact (map_mul_le_mul _ _ _).trans (mul_le_mul (hw _ (Multiset.mem_cons_self ..))
      (ih (fun i hi => hw i (Multiset.mem_cons_of_mem hi))) (apply_nonneg ..)
      (pow_nonneg (zero_le_one.trans hK) _))

theorem law_change (h : P.Budget n D) (hK : 1 ≤ K) (he : 0 ≤ η)
    (hf : ∀ i, testNorm k r (g (.inl (P.free i)) - Q.law (((P.free i).map f).prod)) ≤
      η*K^((P.free i).card+1))
    (hg : ∀ i, ∀ z ∈ P.done i, testNorm k r (g z) ≤ K^Cut.length z) :
    testNorm k r (P.finish C g - Q.law (display f g P)) ≤ D * (η*K^(n+1)) := by
  have hp := zero_le_one.trans hK
  rw [Program.finish,law_display,← sum_sub_distrib]
  simp only [mul_assoc,← mul_sub,← sub_mul]
  refine Program.sum_bound h (fun u => by simp [testNorm]) (by positivity) fun i => ?_
  refine (map_mul_le_mul _ _ _).trans ((mul_le_mul (hf i) (done_price g _ hK (hg i))
    (apply_nonneg ..) (by positivity)).trans ?_)
  rw [mul_assoc,← pow_add]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK ?_) he
  have hn := h.count i
  unfold Program.size at hn
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
