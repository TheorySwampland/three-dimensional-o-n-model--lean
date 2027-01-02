module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Ambient

/-! Read the centered template in its intrinsic finite support and identify the same value on every containing table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Locality (Packed)
open scoped Classical Topology

variable {A I : Type} [Fintype A] [Fintype I]
    {m j n N k : ℕ} {S : Finset Site} {D : Set Site}
    {K : Channel (width m) A} {Q : Model (↥S → A)}
    {B E W r : ℝ}
open Density.Outward (Place Forecast)
open Relay.Layout (domain)
open Relay.Trace.Dilate (layer exact_layer exact_test)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C s d l : ℕ} {p : I → Site} {t t' : ℤ} {x : X}
    {hc : Meet.Mixing.Interior K} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X} {ε H M : ℝ}
local notation "S₀" => domain m (C*n)
local notation "Z₀" => TreeJet.Layout.outer m (2*C*n) (d/16)
local notation "V₀" => TreeJet.Layout.inner m ((C*n)^N) l 0
open Relay.Layout (Placed)
open Survey (Index)

open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Meet.Reading (project)

def sites (p : I → Site) : Finset Site := univ.image p

def letters (mark : Fin 2 → A → ℝ) (p : I → Site) (col : I → Fin 2)
    (z : ↥(sites p) → A) :=
  ∏ i, mark (col i) (z ⟨p i,mem_image_of_mem p (mem_univ i)⟩)

def value (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (s j : ℕ) (V : X → X → (↥(box (j^2)) → A) → Direction)
    (x y : X) (d : ℕ) (p : I → Site) (col : I → Fin 2) (c : Site) :=
  Density.hole U s j V x y c (letters mark p col) *
    ∏ _i : I, Relay.Positive.divisor mark U s (-(j:ℤ)) x d

theorem included {p : I → Site} (h : ∀ i, p i ∈ S) : sites p ⊆ S :=
  image_subset_iff.mpr fun i _ => h i

theorem ambient (hb : Baseline U s (-(j:ℤ))) (hu : Consistent U s (-(j:ℤ)))
    (mark : Fin 2 → A → ℝ) (col : I → Fin 2) (d : ℕ) (h : ∀ i, p i ∈ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)
    {c : Site} (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S) :
    let Q := table hb S x
    value mark U s j V x y d p col c =
      Q.law (word mark U s (-(j:ℤ)) x d p col h * Relay.center Q (V x y ∘ crop hv)) := by
  intro Q
  rw [value,Puncture.ambient_hole hb hu x (included h) hv,← Model.law_mul]
  apply congrArg Q.law
  funext z
  simp only [word,Finset.prod_apply,Exchange.Lift.read,Pi.mul_apply,Finset.prod_mul_distrib,
    Function.comp_apply,letters,map_prod]
  rw [mul_right_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template
end
