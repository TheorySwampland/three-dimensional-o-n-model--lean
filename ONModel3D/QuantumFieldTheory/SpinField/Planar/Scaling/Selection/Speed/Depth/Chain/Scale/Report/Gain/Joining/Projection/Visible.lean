module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Reading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the change of the scalar subtracted during centering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

section

open Finset Carrier.Balance
open UniqueCFT.Report (Law)
open Joining.Transport (Near)

variable {X Y : Type} [Fintype X] [Fintype Y] {p q : Law X} {r s : Law Y}
    {u : X → Y} {f g : X → ℝ} {B C ε : ℝ} {k : ℕ}

theorem posterior_mean (hp : Image p r u) (f : X → ℝ) :
    r.mean (poster p r u f) = p.mean f := by
  rw [← hp.mean,← funext (hp.expect f),expect_mean]

theorem mean_difference (h : Near p q (ε^k)) (hk : 0 < k) (he : 0 ≤ ε)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ B)
    (hm : p.mean (fun x => |f x - g x|) ≤ C*ε^k) (r : Law Y) :
    Moment r k ((C+2*B)*ε) (fun _ => p.mean f - q.mean g) := by
  refine Moment.of_scaled hk (by positivity) he (fun _ => ?_) ?_
  · rw [two_mul]
    exact (abs_sub ..).trans ((add_le_add (p.abs_mean_bound hf)
      (q.abs_mean_bound hg)).trans (le_add_of_nonneg_left hC))
  rw [Law.mean_const,add_mul]
  refine (abs_sub_le _ (p.mean g) _).trans (add_le_add ?_ ?_)
  · rw [← Law.mean_sub]
    exact (p.abs_mean_le _).trans hm
  exact (h hB hg).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hB (one_le_two)) (pow_nonneg he _))

theorem posterior_difference (h : Near p q (ε^k)) (hk : 0 < k) (he : 0 ≤ ε)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ B)
    (hm : p.mean (fun x => |f x - g x|) ≤ C*ε^k) (hp : Image p r u) (hq : Image q s u) :
    Moment r k (2*(C+4*B)*ε) (fun y => poster p r u f y - poster q s u g y) := by
  have hu : Moment p k ((C+2*B)*ε) (fun x => f x - g x) := by
    refine Moment.of_scaled hk (by positivity) he (fun x => ?_)
      (hm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
    rw [two_mul]
    exact (abs_sub ..).trans ((add_le_add (hf x) (hg x)).trans (le_add_of_nonneg_left hC))
  have hv := hp.post hu hk
  have hw := h.posterior hk he hB hg hp hq
  have heq (y : Y) : poster p r u (fun x => f x - g x) y = poster p r u f y - poster p r u g y := by
    obtain ⟨x,rfl⟩ := hp.surj y
    rw [← hp.expect,← hp.expect,← hp.expect,expect_sub]
  have hz := hv.add hw hk
  rw [show 2*(C+4*B)*ε = 2*((C+2*B)*ε + 2*B*ε) by ring]
  simpa only [heq,sub_add_sub_cancel] using hz

end

/-! The finite approximation to a centered score is evaluated as
one and the same function on both sides of the terminal observation. -/

section

open Finset Carrier.Balance
open UniqueCFT.Report (Law)
open Joining.Transport (Near)

variable {X Y : Type} [Fintype X] [Fintype Y] {p q : Law X} {r s : Law Y}
    {u : X → Y} {f g : X → ℝ} {B C ε : ℝ} {k : ℕ}

def adjusted (p : Law X) (r : Law Y) (u : X → Y) (f : X → ℝ) (y : Y) :=
  poster p r u f y - p.mean f

theorem adjusted_bound (hp : Image p r u) (hf : ∀ x, |f x| ≤ B) (y : Y) :
    |adjusted p r u f y| ≤ 2*B := by
  rw [adjusted,two_mul]
  exact (abs_sub ..).trans (add_le_add (hp.bound hf y) (p.abs_mean_bound hf))

theorem adjusted_difference (h : Near p q (ε^k)) (hk : 0 < k) (he : 0 ≤ ε)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ B)
    (hm : p.mean (fun x => |f x - g x|) ≤ C*ε^k) (hp : Image p r u) (hq : Image q s u) :
    Moment r k ((6*C+20*B)*ε) (fun y => adjusted p r u f y - adjusted q s u g y) := by
  have hz := (posterior_difference h hk he hB hC hf hg hm hp hq).sub
    (mean_difference h hk he hB hC hf hg hm r) hk
  rw [show (6*C+20*B)*ε = 2*(2*(C+4*B)*ε+(C+2*B)*ε) by ring]
  refine hz.dom fun y => le_of_eq ?_
  unfold adjusted
  rw [sub_sub_sub_comm]

theorem compare_three {f g v w : Y → ℝ} {D E L : ℝ}
    (hk : 0 < k) (h₁ : Moment r k D (fun y => f y - v y))
    (h₂ : Moment r k E (fun y => v y - w y)) (h₃ : Moment r k L (fun y => g y - w y)) :
    Moment r k (2*(D+2*(E+L))) (fun y => f y - g y) := by
  simpa only [sub_sub_sub_cancel_right,sub_add_sub_cancel] using h₁.add (h₂.sub h₃ hk) hk

end

/-! A finite posterior with its exact scalar removed. All expectations
in this definition are under the same microscopic law. -/

section

open Finset Carrier.Balance
open UniqueCFT.Report (Law)
open Joining.Transport (Near)
open History (Stage origin atIndex Disclosure)
open Real (log)
open scoped Classical

variable {X : Type} {V : Finset Site} {δ ρ : ℝ}

open Filter MeasureTheory
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Joining.Transport renaming reading → readAt
open Joining.Transport (reading_bound reading_diff)
open Real (exp)
open scoped Topology
open Reference Carrier
open Recovery.Letter (Word)
open Tile (Sample record experiment format joint θ Residue)
open Critical.Cut (box_subset)
open Recovery.Layer.Band.Tree (combine)

variable {A U B : Type} [Fintype U] [Nonempty U] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
    {hp : ∀ S x, 0 < entries p S x} {m n j k : ℕ}
    {b : U → B} {l : List (Stage (Word A m × U))}
    {K : Word A m → Law U} {κ : ℝ}

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {q : Letters B} {hq : ∀ S y, 0 < entries q S y} {H : Word A m → Law B}
    {a : Bounds} {ε : ℝ}

local notation "M₀" => a.height A U m l.length
local notation "F₀" => forcing hp hq K b l a.j
local notation "E₀" => a.amount A U m l.length k

def visible (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S y, 0 < entries q S y)
    (K : Word A m → Law U) (b : U → B) (l : List (Stage (Word A m × U))) (j n : ℕ) :=
  adjusted (historyLaw hp K n) (table q hq (box n)) (terminal (b ∘ Prod.snd))
    (charge hp K l j n)

omit [Nonempty A] [Nonempty U] in
theorem Certified.visible_eq (h : Certified a hp hq H K b l) (n : ℕ) :
    fluctuation hq (source hp hq K b l a.j n) =
      (Hilbert.tests q).expand (box n) (visible hp hq K b l a.j n) := by
  rw [source,prediction,predictor,centered_word,Passage.centered]
  have ht := posterior_mean (Joining.Projection.reports h.reports h.output n) (charge hp K l a.j n)
  refine congrArg _ (funext fun y => ?_)
  rw [visible,adjusted,← ht,sub_eq_add_neg]
  rfl

theorem Certified.visible_bound (h : Certified a hp hq H K b l) (n : ℕ) (y : Word B n) :
    |visible hp hq K b l a.j n y| ≤ 2*M₀ :=
  adjusted_bound (Joining.Projection.reports h.reports h.output n) (h.tails.bounded n) y

theorem Certified.visible_tail (h : Certified a hp hq H K b l) (hk : 2 ≤ k) (n : ℕ) :
    Moment (table q hq (box n)) k (2*E₀*exp (-(a.decay k*n)))
      (fun y => readAt hq n F₀ y - visible hp hq K b l a.j n y) := by
  have ht := reading_diff hq n (by omega : 0 < k) ((h.centered hk).2.2 n)
  rw [h.visible_eq] at ht
  simp only [readAt,(Hilbert.sample q hq).average_expand
    (show box n ⊆ box n from le_rfl)] at ht
  exact ht

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
