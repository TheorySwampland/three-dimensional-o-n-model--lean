module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Read

/-! A bounded input cylinder and the marked central sum both have common inner cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {R : Route A (Word A m)} {L : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U}
    (t : Track A R L b G) (hR : R.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

def Test (q : Letters A) (m s r k : ℕ) (δ D : ℝ) (F : Word A (combine s m) → ℝ) : Prop :=
  (∃ n, n ≤ r ∧ ∃ hn : n ≤ s, ∃ f : Word A n → ℝ, (∀ x, |f x| ≤ 1) ∧
    F = f ∘ extract (hn.trans (le_combine s m))) ∨
  ∃ W : Layers A, Decays q k δ D W ∧ F = Update.central m s W

include t hR in
theorem read (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*Update.Fibre.order d k) δ D H)
    (hv : Decays q ((P.reserve+1)*Update.Fibre.order d k) δ D V)
    (he : exp (-(δ*r)) ≤ P.E)
    (h : s ≤ N) (hr : 16 ≤ r) (hs : cover d r ≤ s)
    (hN : Within P (combine N m)) (hc₀ : Update.Fibre.Budget P d)
    (h₁ : Shields P (b ∘ Prod.snd) (record hq L N) d k r)
    (h₂ : Shields P (b ∘ Prod.snd) (record hq L s) d k r)
    {F : Word A (combine s m) → ℝ}
    (hF : Test q m s r ((P.reserve+1)*Update.Fibre.order d k) δ D F) :
    Moment (table z hz (box N)) k (P.err (Update.Fibre.exponent d+5))
      (fun x => PowerSeries.coeff d (response hc hq h H V F x) -
        Update.vary hc hq s d (fun _ => H + V) F (extract h x)) := by
  rcases hF with ⟨n,hn,hn',f,hf',rfl⟩ | ⟨W,hw,rfl⟩
  · exact compare t hR hq hz hh ht hk hd hD hf hv he h hr hs hN hc₀ h₁ h₂
      (g := small P hn' f)
      (small_cut hq P hn' L (Moment.uniform _ _ zero_le_one hf')) (small_read P hn' hn f)
  have hu : r ≤ s := by have := radius_le r d; unfold cover at hs; omega
  exact compare t hR hq hz hh ht hk hd hD hf hv he h hr hs hN hc₀ h₁ h₂
    (cut_root hq L hh (Update.Fibre.order_pos d hk) hd hD hw he hu
      (hN.lower (combine_mono _ h))) (root_read P W hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest
end
