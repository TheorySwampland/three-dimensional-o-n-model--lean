module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Finish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Marker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Forecast
import Mathlib.Tactic.Positivity

/-! Combine the two actual interior predictions with one of the two oriented reference points. The predicted report is integrated only after the two exterior errors have been paid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Critical Filter Finset Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Meet.Erase (inputs)
open Relay.Layout (Placed)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j k s c g N R P d : ℕ} {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {w : List Signal.Mark} {mark : Fin 2 → A → ℝ} {z p : Site} {x : X}
    {hb : Baseline U s (-(j:ℤ))} {hc : Meet.Mixing.Interior K}
    {ε B H G : ℝ}

local notation "Y₀" => Survey.shell m g (Survey.thickness 4 j)
local notation "S₀" => Relay.Layout.domain m (c*j)
local notation "Q₀" => table hb (Relay.Layout.domain m (c*j)) x
local notation "T₀" => Survey.panel K Y₀ mark w
local notation "G₀" => Profile.test U s (-(j:ℤ)) (S := Survey.sites K Y₀ w)
local notation "D₀" => (TreeJet.Layout.outer m ((c*j)^N) R z : Set Site)
local notation "r₀" => Arm.test ε k j
local notation "e₀" => exp (-demand B G (P:ℝ)*j)

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

variable {F F' : (↥(Relay.Layout.domain m (c*j)) → A) → Direction}
    {V : Finset Site}

theorem compare (h : Placed m N (c*j) R z)
    (a : Outward.Place m c j d p) (i : Fin 2)
    (hf : Outward.Forecast hc mark hb x k ε H (demand B G P) a)
    (hG : H ≤ G) (hr : 0 ≤ G)
    (ht : 4 ≤ exp (3*ε*j))
    (hs : StableLaw K (TreeJet.Layout.budget m N) (2*c*j) k r₀ 1 e₀ Q₀)
    (hw : Expense.Record K g j w)
    (hv : Survey.sites K Y₀ w ⊆ S₀)
    (E : Finset (Survey.Index w))
    (hl : ∀ i ∈ E, (↑(inputs K ((Y₀) (w.get i)).2 ((Y₀) (w.get i)).1) : Set Site) ⊆ D₀ᶜ)
    (hB : 1 ≤ B) (he : 0 < ε) (he' : ε ≤ 1)
    (hsaved : Still.Restored K Y₀ mark w hb x k (budget m c) B ε (demand B G P))
    (hV : V ⊆ S₀) (hfee : j*Entry.cost 1 j+V.card ≤ j^budget m c)
    (hx : TreeJet.Local (↑V) F) (hy : TreeJet.Local (↑V) F')
    (hd : ‖p-z‖ = (d:ℝ)) (hR : R ≤ d)
    (u v : Entry.Output A (TreeJet.Layout.report m ((c*j)^N) R z) → Direction)
    (hu : Prediction Q₀ k r₀ D₀ (h.sample hc) F u (exp (G*j)) e₀)
    (hv' : Prediction Q₀ k r₀ D₀ (h.sample hc) F' v (exp (G*j)) e₀) :
    let O := report (Still.channel hv) (Still.values T₀ G₀ x E)
    let R' := fun y : ↥S₀ → A => Exchange.Lift.read mark
      (Relay.Positive.divisor mark U s (-(j:ℤ)) x d) i (y ⟨p,a.point⟩)
    Result k j E.card ε B (total B G) P (Wedge.area Q₀ (h.sample hc) k r₀ u v)
      ((Q₀).law (O*F)) ((Q₀).law (O*F')) ((Q₀).law (R'*F)) ((Q₀).law (R'*F')) := by
  obtain ⟨b,hp,hb'⟩ := hf i
  have hh := hp.mono (Set.Subset.refl _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg (α := ℝ) j))) le_rfl
  have hz := apart h a hd hR
  have h₁ := paired_marker h hc le_rfl hs a.multiplier hw hv E hl
  have h₂ := paired_leg h a hc le_rfl hs hz
  have hn : 1 ≤ budget m c := (by unfold TreeJet.Layout.budget; omega : 1 ≤ TreeJet.Layout.budget m 1).trans
    (enough m c)
  have h₃ := restored hv E hsaved hw domain_size hV hn hfee hu he hx
  have h₄ := restored hv E hsaved hw domain_size hV hn hfee hv' he hy
  have hs' := Still.selected_located hv E hl
  have hη : e₀ ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by unfold demand; have := zero_le_one.trans hB; positivity))
    (Nat.cast_nonneg _))
  have hprice : ∀ o, testNorm k r₀ (Crop.cut B ε k j E.card (Still.retained mark G₀ x E o)) ≤
      Still.charge B ε j E.card := fun _ =>
    (TreeJet.norm_scale (Real.exp_pos _).le (TreeJet.test_le he k _) k _).trans
      (Crop.cut_bound hB _ _ _ _ _)
  have hm := measured hu hv' hh hz hs' h₁ h₂
    (Real.one_le_exp_iff.mpr (mul_nonneg hr (Nat.cast_nonneg _))) hη
    (Still.charge_nonneg hB ε j _) (le_trans (by norm_num : (1:ℝ) ≤ 4) ht) hprice hb' h₃ h₄
  have hn' : E.card ≤ j :=
    (card_le_univ E).trans (by simpa only [Survey.Index,Fintype.card_fin] using hw.parcel.count)
  exact hm.finish a.initial.first.positive he he' hB hn' (nonneg ..) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
