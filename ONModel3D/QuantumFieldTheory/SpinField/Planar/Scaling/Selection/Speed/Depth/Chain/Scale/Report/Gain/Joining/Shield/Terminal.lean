module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Deep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Shield
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Near
import Mathlib.Tactic.Linarith

/-! The coarse annulus gives a predictor independent of the exterior
test. Use the reduced radius because the test is allowed to retain
the last four layers of full records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open Finset StatisticalMechanics
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open Carrier.Balance (innerOutput Exterior)
open Trace (conditional)
open scoped Classical

variable {X Y A : Type} [Fintype X] [Fintype A] {E : ℝ} {m n N : ℕ}

def guess (p : Law X) (f : X → Y) (a : X → A) (w : A → ℝ) (y : Y) :=
  ∑ b, conditional univ p.mass f a y b * w b

theorem guess_cost (p : Law X) (f : X → Y) (a : X → A) (w : A → ℝ)
    (hw : ∀ b, |w b| ≤ 1) (H : X → ℝ) (hh : ∀ x, |H x| ≤ 1) :
    |p.mean (fun x => (w (a x) - guess p f a w (f x)) * H x)| ≤
      Trace.cost univ p.mass (fun x => (f x,H x)) a Prod.fst := by
  let k := fun x => (f x,H x)
  have h := Trace.condition_mean (S := univ) (fun x _ => p.positive x) k a
    (fun y => w y.2 * y.1.2)
  change (∑ x, p.mass x * ∑ b, conditional univ p.mass k a (k x) b * (w b * H x)) =
    ∑ x, p.mass x * (w (a x) * H x) at h
  change |∑ x, p.mass x * ((w (a x) - guess p f a w (f x)) * H x)| ≤ _
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  rw [← h,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_pos (p.positive x)]
  apply mul_le_mul_of_nonneg_left _ (p.positive x).le
  unfold guess
  rw [sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [mul_assoc,← sub_mul,abs_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) (hh x)).trans (hw b))

def coarse (b : X → A) : Ports (Word X N) where
  all i x y := ∀ h : i ∈ box N, x ⟨i,h⟩ = y ⟨i,h⟩
  visible i x y := ∀ h : i ∈ box N, b (x ⟨i,h⟩) = b (y ⟨i,h⟩)
  kept i x y := ∀ h : i ∈ box N, b (x ⟨i,h⟩) = b (y ⟨i,h⟩)

variable {p : Law (Word X N)} {b : X → A}

omit [Fintype X] [Fintype A] in
theorem coarse_test {U : Type} (h : box n ⊆ box N) {H : Word X N → ℝ}
    (hH : Exterior b n H) (a : Word X N → U)
    (ha : ∀ x y, (∀ i : ↥(box N), i.val ∈ box m → x i = y i) → a x = a y) :
    (coarse b).Test (Trace.window m 0) (Trace.window (n-4) 0)
      (fun x => (innerOutput b ((box_subset (Nat.sub_le n 4)).trans h) x,H x)) a Prod.fst := by
  let hn := box_subset (Nat.sub_le n 4)
  let f := innerOutput b (hn.trans h)
  rw [Trace.window,Trace.window,Carrier.Tier.move_zero,Carrier.Tier.move_zero]
  constructor
  · intro x y he
    exact ha x y fun i hi => he _ hi i.property
  · intro x y he i hi hi'
    change f x = f y at he
    exact congrFun he ⟨i,(mem_sdiff.mp hi).1⟩
  · intro x y he hu
    change f x = f y
    funext i
    by_cases hi : i.val ∈ box m
    · exact congrArg b (he _ hi (h (hn i.property)))
    exact hu _ (mem_sdiff.mpr ⟨i.property,hi⟩) (h (hn i.property))
  intro x y he hu
  change f x = f y at he
  refine Prod.ext he (hH x y ?_ (fun i hi => hu _ hi i.property))
  funext i
  by_cases hi : i.val ∈ box (n-4)
  · exact congrFun he ⟨i.val,hi⟩
  exact congrArg b (hu _ hi i.property)

theorem estimate {Z : Type} (q : Law X) (f : X → Y) (r : Y → Z)
    (F : X → ℝ) (hf : ∀ x, |F x| ≤ 1) (outside : (X → ℝ) → Prop)
    (hc : ∀ {U : Type} [Fintype U] (a : X → U), (∀ x y, F x = F y → a x = a y) →
      ∀ H : X → ℝ, outside H →
        Trace.cost univ q.mass (fun x => (r (f x),H x)) a Prod.fst ≤ E) :
    ∃ g : Y → ℝ, ∀ H : X → ℝ, (∀ x, |H x| ≤ 1) → outside H →
      |q.mean (fun x => (F x - g (f x)) * H x)| ≤ E := by
  let S := univ.image F
  let a : X → ↥S := fun x => ⟨F x,mem_image_of_mem _ (mem_univ _)⟩
  have hw (i : ↥S) : |i.val| ≤ 1 := by
    obtain ⟨x,_,he⟩ := mem_image.mp i.property
    rw [← he]
    exact hf x
  refine ⟨guess q (r ∘ f) a Subtype.val ∘ r,fun H hh hH => ?_⟩
  exact (guess_cost q (r ∘ f) a Subtype.val hw H hh).trans
    (hc a (fun _ _ he => Subtype.ext he) H hH)

omit [Fintype A] in
theorem terminal (h : box n ⊆ box N)
    (hd : Joining.Deep p.mass (coarse b) 0 m (n-4) E) :
    Carrier.Balance.Shield p b m h E := by
  intro F hf hF
  let hn := box_subset (Nat.sub_le n 4)
  refine estimate p (innerOutput b h) (project hn) F hf (Exterior b n) ?_
  intro U _ a ha H hH
  have ht := coarse_test (m := m) h hH a (fun x y he => ha x y (hF x y he))
  have he : ∀ x : Word X N, project hn (innerOutput b h x) = innerOutput b (hn.trans h) x :=
    fun _ => rfl
  simp only [he]
  exact hd _ _ _ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
