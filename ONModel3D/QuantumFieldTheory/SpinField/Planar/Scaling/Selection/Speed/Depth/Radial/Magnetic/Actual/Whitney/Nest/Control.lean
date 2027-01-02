module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer

/-! Apply the common posterior display and recover the original moment budget. -/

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
variable {c C ρ : ℝ} {hq : ∀ S x, 0 < entries q S x} {hz : ∀ S x, 0 < entries z S x}

omit [Nonempty A] in
theorem Test.mono {i j : ℕ} {F : Word A (combine s m) → ℝ} {e E : ℝ}
    (h : Test q m s r k δ D F) (hr : r ≤ i) (hk : j ≤ k) (he : e ≤ δ) (hE : D ≤ E) :
    Test q m s i j e E F := by
  rcases h with ⟨n,hn,h'⟩ | ⟨W,hw,rfl⟩
  · exact Or.inl ⟨n,hn.trans hr,h'⟩
  exact Or.inr ⟨W,hw.mono hk he hE,rfl⟩

theorem control (a : Ready P m d k s δ D c C ρ)
    (t : Track A R L b G) (hR : R.kernel = Meet.Terminal.rule hc 0)
    (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 0 < k) (hδ : 0 < δ) (hc' : 0 < c) (hC : 0 ≤ C)
    (hd : Display (blockTable q hq m) L b hz c C)
    (hf : Decays q (input d k) δ D H) (hv : Decays q (input d k) δ D V)
    (h : s ≤ N) (hN : Within P (combine N m)) {F : Word A (combine s m) → ℝ}
    (hF : Test q m s (Update.Ring.start d s) (input d k) δ D F) :
    Moment (table z hz (box N)) k (exp (-(ρ*s)))
      (fun x => PowerSeries.coeff d (response hc hq h H V F x) -
        Update.vary hc hq s d (fun _ => H + V) F (extract h x)) := by
  have h₁ := a.shields hd hc' hC N
  have h₂ := a.shields hd hc' hC s
  have he : input d k = (P.reserve+1)*Update.Fibre.order d k := by rw [input,a.exact]
  rw [he] at hf hv hF
  exact (read t hR hq hz hh ht hk hδ a.large hf hv a.tail h a.guard
    (cover_start _ _) hN a.budget h₁ h₂ hF).mono a.error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest
end
