module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Predictor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare predictions through a common local observable inside
a translated intermediate window. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference StatisticalMechanics
open NonGaussian
open Recovery.Letter (Word)
open Meet.Reading (Hilbert project)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Critical.Cut (box_subset)
open UniqueCFT.Report (Law)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype X]
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {k m n N r s : ℕ} {p : Law (Word X N)} {p' : Law (Word X n)} {b : X → A}
    {F H : Word X N → ℝ} {f g : Word X n → ℝ}
    {ε M B D ρ : ℝ} {v z : Site}

variable {h : box r ⊆ box N} {hw : StatisticalMechanics.move z (box n) ⊆ box N}
    {hi : StatisticalMechanics.move (-z) (box r) ⊆ box n}

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Fintype X] in
theorem sees_crop (b : X → A) (hw : StatisticalMechanics.move z (box n) ⊆ box N) :
    Sees (terminal b) (terminal b ∘ crop hw) :=
  fun _ _ he => congrArg (crop hw) he

omit [Fintype X] in
theorem sees_center (b : X → A) (hw : StatisticalMechanics.move z (box n) ⊆ box N)
    (hi : StatisticalMechanics.move (-z) (box r) ⊆ box n) (h : box r ⊆ box N) :
    Sees (terminal b ∘ crop hw) (innerOutput b h) := by
  have he (x : Word X N) : innerOutput b h x = crop hi (terminal b (crop hw x)) := by
    funext i
    refine congrArg b (congrArg x (Subtype.ext ?_))
    exact (add_neg_cancel_left z i.val).symm
  intro x y hv
  exact (he x).trans ((congrArg (crop hi) hv).trans (he y).symm)

omit [Fintype X] in
theorem reads_center (hw : StatisticalMechanics.move z (box n) ⊆ box N)
    (hz : z ∈ box s) {l : ℕ} (hl : box l ⊆ box n) (hm : s+l ≤ m) (g : Word X l → ℝ) :
    ReadsOn (fun i : ↥(box N) => i.val ∈ box m) ((g ∘ project hl) ∘ crop hw) := by
  intro x y he
  refine congrArg g (funext fun i => ?_)
  exact he (atSite hw ⟨i.val,hl i.property⟩) (add_inside hz i.property hm)

theorem Shield.compare (hs : Shield p b m h ε) (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^k)
    (hu : Image p p' (crop hw)) (hi : StatisticalMechanics.move (-z) (box r) ⊆ box n)
    (hM : 0 < M) (hg : ∀ y, |g y| ≤ M)
    (hG : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) (g ∘ crop hw))
    (hF : Moment p k D (fun x => F x - g (crop hw x)))
    (hf : Moment p' k D (fun y => f y - g y)) :
    Moment p k (8*M*ρ+6*D) (fun x =>
      expect p (terminal b) F x - expect p' (terminal b) f (crop hw x)) := by
  have he := hs.project hk hρ hε hu (sees_crop b hw) (sees_center b hw hi h) hM hg hG
  have hx := hF.post hk (terminal b)
  have hy := (hu.moment _).mpr (hf.post hk (terminal b))
  refine (((hx.add he hk).sub hy hk).mono (N := 8*M*ρ+6*D) (le_of_eq (by ring))).dom
    fun x => le_of_eq (congrArg abs ?_)
  simp only [expect_sub,Function.comp_def]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
