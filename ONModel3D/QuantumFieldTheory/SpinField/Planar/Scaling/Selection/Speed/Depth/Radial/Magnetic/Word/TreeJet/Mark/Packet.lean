module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Endpoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Fix the signed words and the actual gate at one chain mark. Both prices are computed on a single output jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical
namespace Mark

variable {A I J κ α β : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ]
    {S : Finset Site} {k n : ℕ} {r q δ γ ε η M M₀ K H B W V ξ : ℝ}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J} {P : Kernel (↥S → A) I}
    {D : Scalar.Charge I} {E : Scalar.Charge J}
    {f : I → Direction} {U Z : Set Site}
    {X : α → (↥S → A) → Direction} {g : Cut.Slot α β → Direction}
    {L R : κ → Menu (↥S → A)}
    {G : κ → κ → ℝ} {F : Cut.Program α β} {Y : Cut.Wall α β κ}

structure Tuning (M₀ M H K δ γ ε : ℝ) : Prop where
  first : 1 ≤ M₀
  level : M₀ ≤ M
  gate : 5 ≤ M
  weight : 1 ≤ H
  cap : 1 ≤ K
  inner : H*(3*K) ≤ M
  outer : H*(K*M₀) ≤ M
  room : δ ∈ Set.Ioc 0 (1/2)
  narrow : γ ∈ Set.Ioc 0 (1/2)
  offset : 0 ≤ ε
  template : H*(4*γ*K+ε) ≤ δ
  product : H*((γ*K+ε)*M₀) ≤ δ

def inverse (g : Cut.Slot α β → Direction) (Y : Cut.Wall α β κ) (i l : κ) :=
  g (.inr (Y.key i l))

def sealedRow (g : Cut.Slot α β → Direction) (Y : Cut.Wall α β κ) (F : Cut.Program α β)
    (i : κ) := ((Y.outside i).mul F).finish C g

structure Reading (Q : Model (↥S → A)) (T : Kernel (↥S → A) J) (P : Kernel (↥S → A) I)
    (k : ℕ) (r δ γ ε η K H : ℝ) (Z U : Set Site) (X : α → (↥S → A) → Direction)
    (g : Cut.Slot α β → Direction) (Y : Cut.Wall α β κ) (G : κ → κ → ℝ)
    (L R : κ → Menu (↥S → A)) : Prop where
  subset : Z ⊆ U
  ring : Passage Q k r δ η U T P
  fixed : ∀ i l, testNorm k r (inverse g Y i l) ≤ 5 ∧
    testNorm k r (inverse g Y i l - C (G i l)) ≤ δ
  column : ∀ i, (L i).Bound k r ε K H
  row : ∀ i, (R i).Bound k r ε K H
  inside : ∀ i, display X g (Y.inside i) = (L i).value
  outside : ∀ i, display X g (Y.outside i) = (R i).value
  assigned : ∀ i, ∀ a, Passage Q k r γ η U T ((L i).p a)
  remote : ∀ i, ∀ a, Located ((R i).p a) Zᶜ
  stable : ∀ i, ∀ a, Q.Faithful (((R i).p a).join P) k r γ η

def output (Q : Model (↥S → A)) (T : Kernel (↥S → A) J) (P : Kernel (↥S → A) I)
    (k : ℕ) (r δ γ : ℝ) (g : Cut.Slot α β → Direction) (Y : Cut.Wall α β κ)
    (F : Cut.Program α β) (L : κ → Menu (↥S → A)) (f : I → Direction) :=
  Scalar.predicted Q T P k r δ (inverse g Y) (fun i => (L i).inside Q T k r γ) (sealedRow g Y F) f

variable (h : Reading Q T P k r δ γ ε η K H Z U X g Y G L R)
    (ht : Tuning M₀ M H K δ γ ε) (he : 0 ≤ η)
include h ht he

theorem predict (a : Prediction Q k r Z P (display X g F) f (B^n) (η*n*B^n))
    (hb : 3+Fintype.card κ*W^2 ≤ B) (hm : M ≤ W)
    (hc : ∀ i, testNorm k r (contraction g Y F i) ≤ W*B^n) :
    Prediction Q k r U T (display X g (Y.erase F)) (output Q T P k r δ γ g Y F L f)
      (B^(n+1)) (η*((n+1:ℕ):ℝ)*B^(n+1)) := by
  have ha := (a.mono h.subset le_rfl le_rfl).advance h.ring ht.room.1.le ht.room.2 he
  refine erase_price (p := fun i => (L i).inside Q T k r γ) ha (fun i => ?_) hc hb
    (zero_le_one.trans (ht.first.trans (ht.level.trans hm))) he
  rw [h.inside]
  refine ((h.column i).predict (h.assigned i) ht.narrow.1.le ht.narrow.2 he).mono
    (Set.Subset.refl _) (ht.inner.trans hm) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (zero_le_one.trans ht.cap) (by norm_num : (1:ℝ) ≤ 3))
    (zero_le_one.trans ht.weight)) (ht.inner.trans hm)) he

omit [Fintype κ] in
theorem perturbation :
    Scalar.Perturbation k r M δ G (fun i => (L i).real Q T)
      (inverse g Y) (fun i => (L i).inside Q T k r γ) := by
  refine ⟨fun i l => (h.fixed i l).1.trans ht.gate,fun i y => ?_,fun i y => ?_,
    fun i l => (h.fixed i l).2,fun i y =>
    ((h.column i).variation h.ring.positive ht.narrow.1.le ht.narrow.2 ht.offset y).trans ht.template⟩
  · exact (((h.column i).predict (h.assigned i)
      ht.narrow.1.le ht.narrow.2 he).bound y).trans ht.inner
  · exact ((h.column i).real h.ring.positive y).trans ((mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (zero_le_one.trans ht.cap) (by norm_num : (1:ℝ) ≤ 3))
      (zero_le_one.trans ht.weight)).trans ht.inner)

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
