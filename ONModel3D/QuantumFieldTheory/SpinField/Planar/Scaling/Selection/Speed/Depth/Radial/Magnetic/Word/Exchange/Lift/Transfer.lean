module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move a whole directional comparison through one block. Both terms pay the same bounded-test forward error and use the same raised thin record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift

open Filter Finset Real TreeJet WordJet PowerSeries Reference
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s k j m b N : ℕ} {n : ℤ} {x : X}
    {S T : Finset Site} {K : Channel b A} {r η M : ℝ}

open UniqueCFT.Report (Law)
open Survey.History (embed support_mono)
open Meet.Erase (inputs rows)
open Entry (Ring support sample Output)
open Letter.Packet.Field.Overlap (marginal)

variable [Nonempty A] {K₀ : Channel (width m) A}
    {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]

open Expense (pointKernel)
open Wedge (Matches)
open WordJet.Refine (triangle)

theorem report_le {Ω : Type} (P : Kernel Ω I) {f : I → Direction}
    (hf : ∀ i, testNorm k r (f i) ≤ M) (x : Ω) :
    testNorm k r (report P f x) ≤ M := by
  unfold report
  refine (map_sum_le_sum ..).trans (le_trans (sum_le_sum fun i _ =>
    show testNorm k r (C (P.prob x i) * f i) ≤ P.prob x i*M by
      rw [test_scale,abs_of_nonneg (P.nonneg ..)]
      exact mul_le_mul_of_nonneg_left (hf i) (P.nonneg ..)) ?_)
  rw [← sum_mul,P.total,one_mul]

theorem passage (hp : Baseline U s n) (hq : Baseline U s (n+1))
    (hc : Consistent U s n)
    (ha : Survey.Advances K₀ (U n) (U (n+1)) s x k N η)
    (hs : S ⊆ box N) (hr : 0 ≤ r) (hu : r ≤ 1) (hM : 0 ≤ M)
    {f : (↥S → A) → Direction} {g : (↥T → A) → Direction}
    (he : ∀ w : Site → A, report (block K₀ S) f (view (K₀.support S) w) = g (view T w))
    (hf : ∀ z, testNorm k r (f z) ≤ M) :
    testNorm k r ((table hp T x).law g - (table hq S x).law f) ≤ ((k:ℝ)+1)*η*M := by
  rw [← same hp hc x he]
  exact forward hp hq ha hs hr hu hM hf

variable {E : ℝ}

set_option maxHeartbeats 1800000 in
theorem transfer (hp : Baseline U s n) (hq : Baseline U s (n+1))
    (hc : Consistent U s n)
    (ha : Survey.Advances K₀ (U n) (U (n+1)) s x k N η)
    (hs : S ⊆ box N) (hr : 0 ≤ r) (hu : r ≤ 1) (hM : 0 ≤ M)
    {z : Site} (R : Entry.Ring)
    (hz : z ∈ S) (h : support K₀ R ⊆ S) (hd : z ∉ support K₀ R)
    (e : support K₀ (single z) ⊆ T) (e' : support K₀ (deeper R) ⊆ T)
    {f : A → Direction} {g : Output A R → Direction}
    (hf : ∀ i, testNorm k r (f i) ≤ M) (hg : ∀ i, testNorm k r (g i) ≤ M)
    (hobs : Matches (table hq S x) (sample K₀ R h) k r g
      (source (table hq S x) (pointKernel A ⟨z,hz⟩) f (sample K₀ R h)) E) :
    Matches (table hp T x) (sample K₀ (deeper R) e') k r g
      (source (table hp T x) (sample K₀ (single z) e) (at_site z f)
        (sample K₀ (deeper R) e')) (E + 2*((k:ℝ)+1)*η*M) := by
  intro a had
  change Output A R → Direction at a
  have hx := passage hp hq hc ha hs hr hu hM (fun w => joint K₀ R hz h hd e e' w f a)
    (fun y => by
      rw [Pi.mul_apply,Expense.point_report]
      exact (map_mul_le_mul ..).trans ((mul_le_of_le_one_right (apply_nonneg ..)
        (report_le _ had y)).trans (hf _)))
  have hy := passage hp hq hc ha hs hr hu hM (fun w => report_row K₀ R h e' w (g*a))
    (report_le _ fun o => (map_mul_le_mul ..).trans ((mul_le_of_le_one_right
      (apply_nonneg ..) (had o)).trans (hg o)))
  rw [← neg_sub,map_neg_eq_map] at hy
  have hh := (triangle ..).trans (add_le_add hx ((triangle ..).trans (add_le_add (hobs a had) hy)))
  exact hh.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift
end
