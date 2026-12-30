module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reveal the fine letters on a chosen set, keeping all coarse letters
and the output. The private factors in the likelihood cancel between the two laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open Meet.Prefix (collect)
open Meet.Taylor (logChange)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X W F C B : Type} [Fintype X] [Fintype W] [Fintype F] [Fintype C] [Fintype B]
    {L L' : ℕ} {P : Sensor F 0 L} {Q : Sensor F 0 L'} {D : Sensor X 0 L} {D' : Sensor X 0 L'}
    {a : X → F} {c : X → C} {b : X → B} {K : F → Law C} {T : C → B → ℝ}
    {ν : ProbabilityMeasure Ω} {V : Finset Site}

open Tier (mix mix_in mix_out)

def observe (a : X → F) (c : X → C) (b : X → B) (S : Set Site) (i : Site) (x : X) :=
  (if i ∈ S then some (a x) else none,c x,b x)

def view (a : X → F) (c : X → C) (b : X → B) (S : Set Site) (x : ↥V → X) (i : ↥V) :=
  observe a c b S i.val (x i)

omit [Fintype X] [Fintype F] [Fintype C] [Fintype B] in
theorem sees_output (a : X → F) (c : X → C) (b : X → B) (S : Set Site) (V : Finset Site) :
    Sees (view (V := V) a c b S) (fun x => b ∘ x) :=
  fun _ _ h => funext fun i => congrArg (fun z => z.2.2) (congrFun h i)

theorem Grade.obscured (h : Grade D P K T a c b) (σ i z y) :
    ∑ x with (c x,b x) = (z,y), (D.read σ i).mass x =
      ((coarse P K).read σ i).mass z * T z y := by
  have he := h σ i fun _ v w => if (v,w) = (z,y) then 1 else 0
  simp only [Law.mean,mul_ite,mul_one,mul_zero,Prod.mk.injEq,ite_and] at he
  rw [sum_filter]
  simpa [ite_and,coarse,Law.mean,sum_mul,mul_assoc] using he

def extra (K : F → Law C) (T : C → B → ℝ) (S : Set Site) (i : Site) (f : F) (z : C) (y : B) :=
  (if i ∈ S then Fintype.card C * (K f).mass z else (Fintype.card F:ℝ)) * T z y

variable [Nonempty F] [Nonempty C]

theorem Grade.visible (h : Grade D P K T a c b) (S : Set Site) (σ i x) :
    collect (observe a c b S i) (D.read σ i).mass (observe a c b S i x) =
      ((mix P (coarse P K) S).read σ i).mass (a x,c x) * extra K T S i (a x) (c x) (b x) := by
  have h₁ : (Fintype.card C:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h₂ : (Fintype.card F:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases hs : i ∈ S
  · have he : collect (observe a c b S i) (D.read σ i).mass (observe a c b S i x) =
        (P.read σ i).mass (a x) * (K (a x)).mass (c x) * T (c x) (b x) := by
      simpa [collect,observe,hs] using h.atom σ i (a x) (c x) (b x)
    rw [he,mix_in hs,extra,ite_eq_left hs]
    field_simp
  · have he : collect (observe a c b S i) (D.read σ i).mass (observe a c b S i x) =
        ((coarse P K).read σ i).mass (c x) * T (c x) (b x) := by
      simpa [collect,observe,hs] using h.obscured σ i (c x) (b x)
    rw [he,mix_out hs,extra,ite_eq_right hs]
    field_simp

theorem Grade.weight_view (h : Grade D P K T a c b) (ν : ProbabilityMeasure Ω)
    (S : Set Site) (x : ↥V → X) :
    weight (field ν D V) (view a c b S) x =
      (field ν (mix P (coarse P K) S) V).mass (fun i => (a (x i),c (x i))) *
        ∏ i, extra K T S i.val (a (x i)) (c (x i)) (b (x i)) := by
  refine (field_project ν D V (fun i => observe a c b S i.val) (view a c b S x)).trans ?_
  simp only [view,h.visible,prod_mul_distrib,integral_mul_const]
  rfl

theorem Grade.view_score (h : Grade D P K T a c b) (h' : Grade D' Q K T a c b)
    (ν : ProbabilityMeasure Ω) (S : Set Site) (x : ↥V → X) :
    score (field ν D V) (field ν D' V) (view a c b S) x =
      logChange (field ν (mix P (coarse P K) S) V) (field ν (mix Q (coarse Q K) S) V)
        (fun i => (a (x i),c (x i))) := by
  have hp := weight_pos (field ν D V) (view a c b S) x
  rw [h.weight_view] at hp
  have he := right_ne_zero_of_mul hp.ne'
  rw [score,h.weight_view,h'.weight_view,mul_div_mul_right _ _ he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
