module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Sheet

/-! Finite one-step covariance bound with the scalar offset and the clipped tail removed. -/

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
local notation "W₀" => background y m N
local notation "K₀" => channel hc N

set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

local notation "e₀" => fee k C C E E C C C C E E

omit [Nonempty A] in
theorem splice_sheet (ht : K.push p = q) (hr : 0 < r)
    (hc' : 32 ≤ C) (hK : (k:ℝ)+1 ≤ C) (he : 0 ≤ E) (he' : E ≤ 1)
    {g G : Word A (combine N m) → Direction} {Z : Word A N → Direction} {v : Test A N}
    (hU : Measures μ k r C U) (hT : Measures ν k r C T)
    (h : Marginal.Sheet.Ready (N := N) hc hp hq (fun i => (y i).1) H
      (Exterior.read (box j)) k r E C)
    (hv : ∀ z, |v z| ≤ 1) (hB : BoundedJet μ k r C g)
    (h₃ : Sends μ K₀ ν U W₀ T k e₀ g v)
    (h₀ : Sends μ K₀ ν U W₀ T k e₀ (fun _ => 1) (fun _ => 1))
    (h₁ : Sends μ K₀ ν U W₀ T k e₀ g (fun _ => 1))
    (h₂ : Sends μ K₀ ν U W₀ T k e₀ (fun _ => 1) v)
    (h₄ : BoundedJet μ k r E (G-g)) (h₈ : BoundedJet μ k (2*(2*r)) E (G-g))
    (w : Direction) (hz : BoundedJet ν k r E
      (fun x => reverseStep μ K₀ W₀ G x - (Z x + w))) :
    testNorm k 1 (covariance μ U (fun x => (K₀ x).mean v) G -
      covariance ν T v Z) ≤ C^15*E := by
  obtain ⟨L,_,_,hR,_⟩ := h
  have hc₀ : 0 < C := lt_of_lt_of_le (by norm_num) hc'
  have hs := splice (p := μ) (q := ν) (K := K₀) (W := W₀) (V := Marginal.weight H N)
    (L := L ∘ Prod.snd) (c := Exterior.read (box j)) (U := U) (T := T)
    (h := G) (G := Z) (v := v) (g := g)
    (output_box hp hq (support hc N) ht) hr hc₀ hc₀ hR hU hB hT
    hv (weight_one (fun i => (y i).1) (combine N m)) h₃ h₀ h₁ h₂ h₄ h₈ w hz
  exact hs.trans (total_le hc' hK he he')

variable {hn : combine n m ≤ N} {hM : M ≤ N}
    {g : Word A (combine n m) → Direction} {G : Word A (combine N m) → Direction}
    {Z : Word A N → Direction} {ε : ℝ}

theorem whole (ht : K.push p = q) (hr : 0 < r) (ht' : 0 < t)
    (ha : 2*(2*(2*(2*r))) ≤ a) (hb : ((k:ℝ)+1)*B ≤ C) (hj : n ≤ j)
    (hb' : 1 ≤ B) (hc' : 32 ≤ C) (he : 0 ≤ E) (he' : E ≤ 1)
    (hε : ((k:ℝ)+1)*ε ≤ E)
    (h : Testing hc hp hq y H U T hn hM j k t r a B D C E)
    {f : Test A n} (hf : ∀ x, |f x| ≤ 1) (hg : Posterior.Envelope p k a B g)
    (hG : Posterior.Envelope p k (2*(2*r)) ε
      (G - crop (combine_mono m ((le_combine n m).trans hn)) g))
    (w : Direction) (hz : Posterior.Envelope q k r ε
      (fun x => reverseStep μ K₀ W₀ G x - (Z x + w))) :
    let v := lift ((le_combine n m).trans hn) f
    testNorm k 1 (covariance μ U (fun x => (K₀ x).mean v) G -
      covariance ν T v Z) ≤ C^15*E := by
  intro v
  let h' := (le_combine n m).trans hn
  have ha₀ : 0 < a := by omega
  have h₀ : Posterior.Envelope p k a B (fun _ : Word A (combine n m) => 1) :=
    from_jet hp ha₀ ((one_bound (tableAt (m := m) hp n) k a).mono hb')
  have h₁ : ∀ _ : Word A n, |(1:ℝ)| ≤ 1 := fun _ => abs_one.le
  have hB : BoundedJet μ k r C (crop (combine_mono m h') g) :=
    (((hg.mono le_rfl (by omega : r ≤ a) le_rfl).lifted
      (combine_mono m h')).jet hp hr).mono hb
  have hK : (k:ℝ)+1 ≤ C :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ (k:ℝ)+1) hb').trans hb
  have h₄ := ((hG.mono le_rfl (by omega : r ≤ 2*(2*r)) le_rfl).jet hp hr).mono hε
  have h₈ := (hG.jet hp (by omega)).mono hε
  refine splice_sheet hc hp hq (j := j) (y := y) (H := H) (v := v) (G := G) (Z := Z)
    ht hr hc' hK he he' h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 (fun _ => hf _) hB
    ?_ ?_ ?_ ?_ h₄ h₈ w ((hz.jet hq hr).mono hε)
  · exact submit hc hp hq ht hr ht' ha hb hj h hf hg
  · exact submit hc hp hq (f := fun _ => 1) (g := fun _ => 1) ht hr ht' ha hb hj h h₁ h₀
  · exact submit hc hp hq (f := fun _ => 1) ht hr ht' ha hb hj h h₁ hg
  · exact submit hc hp hq (g := fun _ => 1) ht hr ht' ha hb hj h hf h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
