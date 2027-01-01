module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Transfer
import Mathlib.Tactic.Positivity

/-! A single random block suffices for the whole word. Disjoint supports at the coarse level let every private ring be raised jointly without multiplying approximation errors. -/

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

theorem word (K₀ : Channel (width m) A) (R : ι → Entry.Ring)
    (h : ∀ i, support K₀ (R i) ⊆ S) (e : ∀ i, support K₀ (deeper (R i)) ⊆ T)
    (hd : Pairwise fun i j => Disjoint (support K₀ (R i)) (support K₀ (R j)))
    (w : Site → A) (f : ∀ i, Output A (R i) → Direction) :
    report (block K₀ S) (∏ i, report (sample K₀ (R i) (h i)) (f i)) (view (K₀.support S) w) =
      (∏ i, report (sample K₀ (deeper (R i)) (e i)) (f i)) (view T w) := by
  let P := fun i => sample K₀ (R i) (h i)
  let V := fun i => sample K₀ (deeper (R i)) (e i)
  rw [report_independent P f,report_independent V f,average]
  refine sum_congr rfl fun y _ => congrArg (· * ∏ i, f i (y i)) (congrArg C ?_)
  let g := fun i (z : ↥(support K₀ (R i)) → A) => (rows K₀ (R i).2 (R i).1 z).mass (y i)
  refine (Survey.History.factor K₀ (view (K₀.support S) w)
    (fun i => support K₀ (R i)) h hd g univ).trans ?_
  refine prod_congr rfl fun i _ => ?_
  change _ = ((K₀.block (support K₀ (R i)) (view (K₀.support (support K₀ (R i))) w)).bind
    (rows K₀ (R i).2 (R i).1)).mass (y i)
  rfl

theorem word_forward (hp : Baseline U s n) (hq : Baseline U s (n+1))
    (hc : Consistent U s n)
    (ha : Survey.Advances K₀ (U n) (U (n+1)) s x k N η)
    (hs : S ⊆ box N) (hr : 0 ≤ r) (hu : r ≤ 1) (hM : 0 ≤ M)
    (R : ι → Entry.Ring) (h : ∀ i, support K₀ (R i) ⊆ S)
    (e : ∀ i, support K₀ (deeper (R i)) ⊆ T)
    (hd : Pairwise fun i j => Disjoint (support K₀ (R i)) (support K₀ (R j)))
    (f : ∀ i, Output A (R i) → Direction) (hf : ∀ i o, testNorm k r (f i o) ≤ M) :
    testNorm k r ((table hp T x).law (∏ i, report (sample K₀ (deeper (R i)) (e i)) (f i)) -
      (table hq S x).law (∏ i, report (sample K₀ (R i) (h i)) (f i))) ≤
        ((k:ℝ)+1)*η*M^(Fintype.card ι) := by
  rw [← same hp hc x (word K₀ R h e hd · f)]
  refine forward hp hq ha hs hr hu (pow_nonneg hM _) fun y => ?_
  rw [Finset.prod_apply]
  simpa only [prod_const,card_univ] using WordJet.prod_le (test_one k r).le univ
    (fun i => report (sample K₀ (R i) (h i)) (f i) y) (B := fun _ => M)
    (fun i _ => report_le _ (hf i) y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift
end
