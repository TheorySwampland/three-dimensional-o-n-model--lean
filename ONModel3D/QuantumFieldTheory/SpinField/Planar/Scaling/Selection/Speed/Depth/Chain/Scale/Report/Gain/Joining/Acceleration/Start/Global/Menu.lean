module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Gate

/-! Collect site-labelled insertion rows on one sphere. Projecting to a smaller set retains exactly its own rows whenever the old support lies inside it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

variable {a b c : Wide} {l j r : ℕ} {K : Kernel I Z M m} {T : Reading I Z M m}

variable [Fintype I] [DecidableEq I] (L : I → Kernel I Z M m) (A : Finset I)
    (ha : ∀ (p : I) (a : Wide) (i : ℕ) (w : Surface.State I Z M m), ∀ f : Table.Map (Surface.State I Z M m),
      (∀ v : Surface.State I Z M m, v.1.seen = insert p w.1.seen → f v = 0) → N.eval _ (L p a i w) f = 0)
local notation "used" => (fun w : W => Finset.card (Activation.Label.seen (Prod.fst w)))

def menu : Kernel I Z M m := fun a i w => ∑ p, L p a i w

include ha in
theorem menu_gate (a : Wide) (i : ℕ) (w : W) :
    gate A (menu L a i w) =
      if w.1.seen ⊆ A then ∑ p ∈ A, L p a i w else 0 := by
  rw [menu,map_sum]
  have hg (p : I) := gate_fixed A (L p a i w) (insert p w.1.seen) (ha p a i w)
  simp only [hg,insert_subset_iff]
  by_cases h : w.1.seen ⊆ A
  · simp only [h,and_true,ite_true,← sum_filter]
    rw [show univ.filter (fun p => p ∈ A) = A by ext; simp]
  simp only [h,and_false,ite_false,sum_const_zero]

include ha in
theorem menu_grade (a : Wide) (i : ℕ) (w : W) :
    menu L a i w ∈ Activation.grade used (w.1.seen.card+1) := by
  refine (Activation.grade used _).sum_mem fun p _ => ?_
  intro f hf
  refine ha p a i w f fun v he => hf v ?_
  change v.1.seen.card ≤ _
  rw [he]
  exact card_insert_le ..

omit [DecidableEq I] in
theorem menu_bound (hr : η.val < θ.val) (hB : 1 ≤ B)
    (hm : ∀ p a i f, Measurable fun x => N.eval _ (L p a i x) f)
    (hc : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i w A,
      ∑ p ∈ A, ‖L p a i w‖ ≤ (A.card + mass w) * B^(i+1)) :
    Bound η θ (Fintype.card I) B (menu L) where
  room := hr
  one := hB
  test a i f := by
    simp only [menu,map_sum,_root_.sum_apply]
    exact Finset.measurable_fun_sum _ fun p _ => hm p a i f
  cost a hl hu i w := (norm_sum_le ..).trans (by simpa only [card_univ] using hc a hl hu i w univ)

include ha in
theorem menu_cost (hc : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i w A,
    ∑ p ∈ A, ‖L p a i w‖ ≤ (A.card + mass w) * B^(i+1))
    (hB : 1 ≤ B) (a : Wide) (hl : η.val ≤ a.val) (hu : a.val ≤ θ.val)
    (i : ℕ) (w : W) :
    ‖gate A (menu L a i w)‖ ≤ (A.card + mass w) * B^(i+1) := by
  rw [menu_gate L A ha]
  split
  · exact (norm_sum_le ..).trans (hc a hl hu i w A)
  rw [norm_zero]
  exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) (mass_nonneg w))
    (pow_nonneg (zero_le_one.trans hB) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
