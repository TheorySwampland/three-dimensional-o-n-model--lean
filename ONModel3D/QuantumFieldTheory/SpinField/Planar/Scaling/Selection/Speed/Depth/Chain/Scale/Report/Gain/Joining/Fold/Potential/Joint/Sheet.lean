module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.SignedPass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Sheet.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Reveals

/-! Test the local reverse law and the two exterior subtractions on their own radii in a common larger experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)


open Reference
open Meet.Taylor (table)
open Meet.Terminal (support)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine le_combine)
open Update.Ring (combine_mono)
open Recovery.Letter (Word)
open Reverse (Test lift)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (channel tableAt background Clip crop projection projection_eq fine_lift fine_size from_jet)
open Marginal (weight_one)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n M N j k t r a s : ℕ} {K : Channel (width m) A}
    {p q : Letters A} (hc : Meet.Mixing.Interior K)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    {E B D C : ℝ} {y : ℕ → Update.Power.Pair A s} {H : ℕ → Update.Layers A}
    {U : Word A (combine N m) → Direction} {T : Word A N → Direction}

local notation "μ" => tableAt (m := m) hp N
local notation "ν" => table q hq (box N)
local notation "W" => background y m N
local notation "K₀" => channel hc N
local notation "c₀" => (Exterior.read (box j) : Word A N → _)

set_option maxHeartbeats 1700000

def Testing (y : ℕ → Update.Power.Pair A s) (H : ℕ → Update.Layers A)
    (U : Word A (combine N m) → Direction) (T : Word A N → Direction)
    (hn : combine n m ≤ N) (hM : M ≤ N) (j k t r a : ℕ) (B D C E : ℝ) : Prop :=
  let h := (le_combine n m).trans hn
  (∀ d ≤ k, ∀ g : Word A (combine n m) → Direction, Posterior.Envelope p k a B g →
    |coeff d (reading μ U (crop (combine_mono m h) g)) -
      coeff d (reading ν T (projection hc hp y hn g))| ≤ E) ∧
  (∀ d ≤ k, ∀ F, BoundedJet (table q hq (box M)) k t (((k:ℝ)+1)*D) F →
    |coeff d (reading ν T (centeredTest ν (Exterior.read (box j)) (Marginal.weight H N) (crop hM F)))| ≤ E) ∧
  (∀ (f : Test A n), (∀ x, |f x| ≤ 1) → ∀ g : Word A (combine n m) → Direction,
    Posterior.Envelope p k a B g →
    let G := crop (combine_mono m h) g
    Clip q k (max (2*(2*r)) t) D E hM (coarse μ K₀ (background y m N) G (lift h f)) ∧
    Clip q k (max (2*(2*r)) t) D E hM (reverseStep μ K₀ (background y m N) (fine K₀ G (lift h f)))) ∧
  Measures μ k r C U ∧ Measures ν k r C T ∧
  Marginal.Sheet.Ready (N := N) hc hp hq (fun i => (y i).1) H (Exterior.read (box j)) k r E C

variable {hn : combine n m ≤ N} {hM : M ≤ N}

theorem submit (ht : K.push p = q) (hr : 0 < r) (ht' : 0 < t)
    (ha : 2*(2*(2*(2*r))) ≤ a) (hb : ((k:ℝ)+1)*B ≤ C) (hj : n ≤ j)
    (h : Testing hc hp hq y H U T hn hM j k t r a B D C E)
    {f : Test A n} (hf : ∀ x, |f x| ≤ 1)
    {g : Word A (combine n m) → Direction} (hg : Posterior.Envelope p k a B g) :
    let h := (le_combine n m).trans hn
    Sends μ K₀ ν U W T k (fee k C C E E C C C C E E)
      (crop (combine_mono m h) g) (lift h f) := by
  intro l d hd
  obtain ⟨h₁,h₂,h₃,_,hT,L,hL,_,hR,hV,_⟩ := h
  have hi : Independent K₀ c₀ (lift l f) :=
    independent (support hc N) (Critical.Cut.box_subset l) sdiff_subset
      (disjoint_left.mpr fun _ hv he => (mem_sdiff.mp he).2 (Critical.Cut.box_subset hj hv)) f
  have hm := (hg.mono le_rfl ha le_rfl).lifted (combine_mono m l)
  obtain ⟨h₄,h₅⟩ := h₃ f hf g hg
  refine signed_transfer μ _ hr hq hd ht' hi (fun _ => hf _)
    (output_box hp hq (support hc N) ht) (weight_one _ _) (weight_one H _)
    (fun x z e => hL x.2 z.2 e) hR ((hm.jet hp (by omega)).mono hb)
    hT hV h₄ h₅ (h₂ d hd) ?_
  rw [fine_lift hc l,projection_eq hc hp y hn]
  exact h₁ d hd _ (fine_size hc hp (by omega) hf hg)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
