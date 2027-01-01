module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Mark.Packet
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compute the actual sealedRow with real exterior rows. -/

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

def allowance (η H K V B : ℝ) (n : ℕ) :=
  η*B^n + (η*(V*B^n) + (η*n*B^n*(H*K)+H*(η*(K*B^n))))

theorem allowance_ge (he : 0 ≤ η) (hh : 1 ≤ H) (hk : 1 ≤ K) (hv : 0 ≤ V)
    (hb : 1 ≤ B) : η*B^n ≤ allowance η H K V B n := by
  unfold allowance
  exact le_add_of_nonneg_right (by positivity)

structure Link (Q : Model (↥S → A)) (T : Kernel (↥S → A) J) (P : Kernel (↥S → A) I)
    (k n : ℕ) (r η B V M₀ : ℝ) (Z : Set Site) (X : α → (↥S → A) → Direction)
    (g : Cut.Slot α β → Direction) (Y : Cut.Wall α β κ) (F : Cut.Program α β)
    (D : Scalar.Charge I) (E : Scalar.Charge J) (f : I → Direction) : Prop where
  rate : 1 ≤ B
  base : 0 ≤ V
  paired : Prediction Q k r Z P (display X g F) f (B^n) (η*n*B^n)
  closed : ∀ i, testNorm k r (sealedRow g Y F i -
    Q.law (display X g (Y.outside i)*display X g F)) ≤ η*(V*B^n)
  fare : Q.fare P k r f ≤ M₀ * D.mass k r f
  mass : E.mean (Q.average T P (fun i => testNorm k r (f i))) ≤
    M₀ * D.mass k r f + η*B^n

variable (h : Reading Q T P k r δ γ ε η K H Z U X g Y G L R)
    (ht : Tuning M₀ M H K δ γ ε) (he : 0 ≤ η)
    (a : Link Q T P k n r η B V M₀ Z X g Y F D E f)
local notation "Y₀" => allowance η H K V B n

local notation "z₀" => output Q T P k r δ γ g Y F L f

include h ht a

omit [Fintype κ] in
theorem exterior (i : κ) : testNorm k r ((R i).exterior Q P f) ≤ M*D.mass k r f := by
  have hp := D.mass_pos k r f
  refine ((h.row i).exterior f).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left a.fare
    (mul_nonneg (zero_le_one.trans ht.weight) (zero_le_one.trans ht.cap))).trans ?_
  rw [← mul_assoc,mul_assoc H]
  exact mul_le_mul_of_nonneg_right ht.outer hp

include he

omit [Fintype κ] in
theorem compare (i : κ) :
    testNorm k r (sealedRow g Y F i-(R i).exterior Q P f) ≤ δ*D.mass k r f + Y₀ := by
  have hc := a.closed i
  rw [h.outside] at hc
  have hi := (h.row i).compare (h.stable i) (h.remote i) ht.narrow.1.le ht.offset he a.paired hc
  have hp := D.mass_pos k r f
  have hg := ht.narrow.1
  have hh := ht.weight
  have hk := ht.cap
  have hε := ht.offset
  have hb := a.rate
  unfold allowance
  linarith only [hi,mul_le_mul_of_nonneg_left a.fare (by positivity : 0 ≤ H*(γ*K+ε)),
    mul_le_mul_of_nonneg_right ht.product hp,show 0 ≤ η*B^n by positivity]

omit h [Fintype κ] in
theorem total :
    E.mean (Q.average T P (fun i => testNorm k r (f i))) ≤ M*D.mass k r f + Y₀ :=
  a.mass.trans (add_le_add (mul_le_mul_of_nonneg_right ht.level (D.mass_pos ..))
    (allowance_ge he ht.weight ht.cap a.base a.rate))

omit h [Fintype κ] in
theorem paid : 0 ≤ Y₀ :=
  (mul_nonneg he (pow_nonneg (zero_le_one.trans a.rate) _)).trans
    (allowance_ge he ht.weight ht.cap a.base a.rate)

theorem start : E.mass k r z₀ ≤ Scalar.entrance κ M * (D.mass k r f + Y₀) :=
  Scalar.first_price (a := sealedRow g Y F) (b := fun i => (R i).exterior Q P f) ht.room.1.le ht.room.2
    (paid ht he a) (ht.first.trans ht.level) (perturbation h ht he)
    (exterior h ht a) (compare h ht he a) (total ht he a)

theorem travel (hE : E.Domination M)
    (hs : Scalar.Step D E q M ξ
      (Scalar.sweep Q T P G (fun i => (L i).real Q T) (fun i => (R i).row Q P))) :
    Scalar.Travel D E q M (M*(Scalar.price κ M*δ))
      (((k:ℝ)+1)*(ξ*B^n)+M*(Scalar.price κ M * Y₀)) k r f z₀ :=
  Scalar.travel (a := sealedRow g Y F) (b := fun i => (R i).exterior Q P f) ht.room.1.le ht.room.2 (paid ht he a)
    (ht.first.trans ht.level) (perturbation h ht he) (exterior h ht a)
    (compare h ht he a) (total ht he a) (pow_nonneg (zero_le_one.trans a.rate) _)
    a.paired.bound hE _ (fun i => (R i).slice Q P f r) hs

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
