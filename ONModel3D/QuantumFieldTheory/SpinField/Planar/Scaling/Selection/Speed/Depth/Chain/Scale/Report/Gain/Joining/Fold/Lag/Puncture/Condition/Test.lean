module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Balance
import Mathlib.Tactic.Positivity

/-! Use deterministic reports of just the occupied sites. All moment bounds are taken under the unchanged real law of the common cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {Q : Model Ω} {T : Kernel Ω Y} {k : ℕ} {Z : ℝ}

def Strong (Q : Model Ω) (k : ℕ) (Z : ℝ) (F : Ω → Direction) :=
  BoundedJet (baseline Q) k 72 Z F

variable {F G : Ω → Direction}

theorem Strong.mul (h : Strong Q k Z F) (g : Strong Q k Z G) : Moderate Q k Z (F*G) :=
  BoundedJet.product (r := 36) h g

theorem strong_uniform (hZ : 0 ≤ Z) (h : ∀ i, testNorm k 1 (F i) ≤ Z) :
    Strong Q k Z F :=
  Moment.uniform _ _ hZ fun i => (abs_of_nonneg (apply_nonneg ..)).trans_le (h i)

theorem Strong.moderate (h : Strong Q k Z F) (hZ : 1 ≤ Z) :
    Moderate Q k Z F := by
  have hu : Strong Q k Z 1 := strong_uniform (zero_le_one.trans hZ) fun _ =>
    (test_one ..).trans_le hZ
  exact (mul_one F) ▸ h.mul hu

theorem reveal_paid (h : Moderate Q k Z F) (p : Ω → I) (f : I → Direction)
    (he : report (Kernel.reveal p) f = F) :
    moment Q (Kernel.reveal p) k 36 f ≤ Z^72 := by
  have hm := reveal_le p f he h
  rwa [← sq,← pow_mul] at hm

variable {A : Type} [Fintype A] {S : Finset Site}
    {W D : Set Site} {P : Model (↥S → A)} {R : Kernel (↥S → A) Y}

omit [Fintype A] in
theorem functions_mul {F G : (↥S → A) → Direction}
    (hf : Local W F) (hg : Local W G) : Local W (F*G) :=
  fun x y h => congrArg₂ (· * ·) (hf x y h) (hg x y h)

theorem localized (a : A) (D : Set Site) :
    Located (Kernel.reveal (restrictTo (S := S) a D)) D := by
  intro x y h
  have he : restrictTo a D x = restrictTo a D y := by
    funext i
    by_cases hi : i.val ∈ D
    · simp only [restrictTo,ite_eq_left hi,h i hi]
    simp only [restrictTo,ite_eq_right hi]
  simp only [Kernel.reveal,he]
  funext i
  by_cases hi : restrictTo a D y = i
  · simp only [ite_eq_left hi]
  simp only [ite_eq_right hi]

structure Test (Q : Model (↥S → A)) (T : Kernel (↥S → A) Y)
    (W D : Set Site) (k : ℕ) (Z : ℝ) : Prop where
  large : 64 ≤ Z
  order : (k+1:ℝ) ≤ Z
  budget : Budget Q k Z
  positive : ∀ o, 0 < Q.charge T o
  tiny : ∀ {I J : Type} [Fintype I] [Fintype J] (U : Kernel (↥S → A) I)
    (V : Kernel (↥S → A) J), Located U W → Located V D → Small Q T U V k Z

theorem Test.one (h : Test P R W D k Z) : 1 ≤ Z :=
  le_trans (by norm_num : (1:ℝ) ≤ 64) h.large

variable [Nonempty A] {X O M : (↥S → A) → Direction}

theorem Test.apply (h : Test P R W D k Z) (hx : Local W X) (ho : Local D O)
    (hm : Moderate P k Z X) (hu : Moderate P k Z O) {e : Y → Direction}
    (he : Weight P R k Z e) :
    testNorm k 1 (difference P R e X O) ≤ Z⁻¹ := by
  let a := Classical.arbitrary A
  have hf := report_exterior a hx
  have hg := report_exterior a ho
  have ht := h.tiny _ _ (localized a W) (localized a D)
  have hi := ht.bound h.budget h.large h.order h.positive he
    (reveal_paid hm _ _ hf) (reveal_paid hu _ _ hg)
  rwa [hf,hg] at hi

theorem Test.plain (h : Test P R W D k Z) (hx : Local W X) (ho : Local D O)
    (hm : Strong P k Z X) (hu : Strong P k Z O) :
    testNorm k 1 (P.law (O * report R (forecast P R X)) - P.law (O * X)) ≤ Z⁻¹ := by
  rw [Condition.plain,map_neg_eq_map]
  exact h.apply hx ho (hm.moderate h.one) (hu.moderate h.one) (Or.inl rfl)

theorem Test.remove (h : Test P R W D k Z) (hm : Local W M) (hx : Local D X)
    (hm' : Strong P k Z M) (hx' : Strong P k Z X) (ho' : Strong P k Z O) :
    testNorm k 1 (P.law (O * report R (variation P R M X))) ≤ Z⁻¹ := by
  rw [Condition.remove P R h.positive]
  exact h.apply hm hx (hm'.moderate h.one) (hx'.moderate h.one)
    (.inr ⟨O,ho'.moderate h.one,rfl⟩)

theorem Test.restore (h : Test P R W D k Z) (hm : Local W M) (hx : Local W X)
    (ho : Local D O) (hm' : Strong P k Z M) (hx' : Strong P k Z X) (ho' : Strong P k Z O) :
    testNorm k 1 (P.law (O * report R (forecast P R M) * X) +
      P.law (O * report R (variation P R M X)) - P.law (O * (M*X))) ≤ Z⁻¹ + Z⁻¹ := by
  rw [Condition.restore]
  exact (map_sub_le_add ..).trans (add_le_add
    (h.apply hx ho (hx'.moderate h.one) (ho'.moderate h.one) (.inr ⟨M,hm'.moderate h.one,rfl⟩))
    (h.apply (functions_mul hm hx) ho (hm'.mul hx') (ho'.moderate h.one) (.inl rfl)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
