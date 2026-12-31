module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.View
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Coefficient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare a prefix response across a translated restriction. The inner reports can differ from the final observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Critical.Cut (box_subset)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Meet.Reading.Orbit.Insertion (Degree)
open scoped Classical

variable {X A B : Type} {s r a m n k N l d t i j : ℕ} {z : Site}
    {f g : Word X s → ℝ} {P : Precision} {R : Finset (Fin (d+1))}
variable [Fintype X] {p : Law (Word X N)} {b : Site → X → A}
    {ε ρ : ℝ} {F G : Word X N → ℝ}
variable {q : Law (Word X n)} {c : Site → X → A} {y : X → B}
    {hw : StatisticalMechanics.move z (box n) ⊆ box N}
    {U V : Word X n → ℝ}

structure Aperture (P : Precision) (p : Law (Word X N)) (q : Law (Word X n))
    (b c : Site → X → A) (y : X → B) (hw : StatisticalMechanics.move z (box n) ⊆ box N)
    (k d r : ℕ) : Prop where
  large : 64 ≤ r
  space : 20*r ≤ n
  cover : n ≤ N
  center : z ∈ box (r/4)
  order : 0 < k
  price : Fibre.Budget P d
  marginal : Image p q (crop hw)
  agree : ViewMatch b c z n
  active : BarrierBand P p b (2^d*k) r
  final : BarrierBand P p (fun _ => y) k r

theorem response_cap (P : Precision) (p : Law (Word X N)) {I : Type}
    (u : Word X N → I) (d : ℕ) (hf : ∀ x, |F x| ≤ P.H^12)
    (hg : ∀ x, |G x| ≤ P.H^12) (x : Word X N) :
    |Fibre.response p u d F G x| ≤ P.H^(13*(d+1)) := by
  have ha : 3 ≤ P.H := le_trans (by norm_num) P.large
  refine (Fibre.response_bound p u (P.pow_pos _).le hf hg x d).trans ?_
  rw [← pow_mul,show 13*(d+1) = (d+1)+12*(d+1) by omega,pow_add]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by norm_num) ha d).trans (P.pow_mono (Nat.le_succ _))) (P.pow_pos _).le

theorem Aperture.across (h : Aperture P p q b c y hw k d r) :
    Across p (chart b) k P.E (fun i => i.val ∈ box (3*r))
      (fun i => i.val ∉ domain (6*r+32)) := by
  have h₁ := h.large
  have h₂ := h.space
  have h₃ := h.cover
  intro Z W M D
  exact BarrierBand.separate (m := 3*r) (n := 6*r+32) h.active h.order (Nat.le_mul_of_pos_left _ (by positivity))
    (by omega) (by omega) (by omega)

theorem Aperture.active_project (h : Aperture P p q b c y hw k d r)
    (hu : ∀ x, |U x| ≤ P.H^12) (hU : ReadsOn (fun i : ↥(box n) => i.val ∈ box (2*r)) U)
    (hv : ∀ x, |V x| ≤ P.H^12) (hV : ReadsOn (fun i : ↥(box n) => i.val ∈ box (2*r)) V) :
    Moment p k (P.err (12*(d+1)+1)) (fun x =>
      Fibre.response p (chart b) d (U ∘ crop hw) (V ∘ crop hw) x -
      Fibre.response q (subchart c (7*r)) d U V (crop hw x)) := by
  have h₁ := h.large
  have h₂ := h.space
  have h₃ := h.cover
  have hl : box (6*r+32) ⊆ box N := box_subset (by omega)
  have hs := h.active (by omega : r ≤ 6*r+32) (by omega : 2*(3*r)+32 ≤ 6*r+32) hl
  refine (hs.project h.marginal (h.agree.sees hw (7*r))
    (h.agree.covers hw h.center (by omega) (by omega) hl) h.order P.positive.le le_rfl
    (P.pow_pos _) (P.pow_pos _) hu (reads_crop hU hw h.center (by omega))
    hv (reads_crop hV hw h.center (by omega))).mono ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h.price.projection
    (P.err_nonneg (12*(d+1)))).trans_eq (P.err_next _))
  rw [Precision.err,pow_mul,pow_succ]
  ring

theorem Aperture.final_project (h : Aperture P p q b c y hw k d r)
    (hu : ∀ x, |U x| ≤ P.H^i) (hU : ReadsOn (fun i : ↥(box n) => i.val ∈ box (7*r)) U) :
    Moment p k (P.err (i+1)) (fun x =>
      expect p (terminal y) (U ∘ crop hw) x - expect q (terminal y) U (crop hw x)) := by
  have h₁ := h.large
  have h₂ := h.space
  have h₃ := h.cover
  have hl : box (17*r) ⊆ box N := box_subset (by omega)
  have hs := h.final (by omega : r ≤ 17*r) (by omega : 2*(8*r)+32 ≤ 17*r) hl
  have he := hs.localize h.order P.positive.le le_rfl (P.pow_pos i) (fun x => hu (crop hw x))
    (reads_crop hU hw h.center (by omega)) (sees_crop y hw)
    (sees_center y hw (move_inside (neg_inside h.center) (by omega)) hl)
  refine (he.mono (N := P.err (i+1)) ?_).dom fun x => ?_
  · rw [mul_assoc]
    exact P.err_increase (by norm_num) i
  exact le_of_eq (congrArg (fun z => |expect p (terminal y) (U ∘ crop hw) x - z|)
    (h.marginal.fibre (terminal y) U x).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
