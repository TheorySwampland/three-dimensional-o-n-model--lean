module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Weighted

/-! Compare two records on all tests supported in one set. Their ambient domains can have different sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

variable {U : Type} [MeasurableSpace U] {Y Z : Finset Site} {C : ℝ}
    (E : Record F U η θ C Z) (sites : W → Finset Site) (whereAt : U → Finset Site)
    (φ : U → W)

def Inside (sites : W → Finset Site) (Y : Finset Site) (f : Table.Map W) :=
  ∀ w, ¬sites w ⊆ Y → f w = 0

structure Scope (Y : Finset Site) : Prop where
  measurable : Measurable φ
  graph : ∀ w, D.graph (φ w) = E.graph w
  position : ∀ w, sites (φ w) = whereAt w
  outside : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i (f : Table.Map W),
    Inside sites Y f → ∀ w, ¬sites w ⊆ Y → N.eval W (D.run a i w) f = 0
  run : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i (f : Table.Map W),
    Inside sites Y f → ∀ w, N.eval W (D.run a i (φ w)) f =
      N.eval U (E.run a i w) (N.pre φ measurable f)

variable {D E sites whereAt φ}

def Equivalent (sites : W → Finset Site) (Y : Finset Site) (φ : U → W)
    (hφ : Measurable φ) (x : N W) (y : N U) :=
  ∀ f, Inside sites Y f → N.eval _ x f = N.eval _ y (N.pre φ hφ f)

namespace Equivalent
variable {hφ : Measurable φ} {x x' : N W} {y y' : N U}

theorem zero : Equivalent sites Y φ hφ 0 0 := by
  intro f _
  rw [map_zero,map_zero,_root_.zero_apply,_root_.zero_apply]

theorem smul (h : Equivalent sites Y φ hφ x y) (c : ℝ) :
    Equivalent sites Y φ hφ (c • x) (c • y) := by
  intro f hf
  rw [map_smul,map_smul,_root_.smul_apply,_root_.smul_apply,h f hf]

theorem add (h : Equivalent sites Y φ hφ x y) (h' : Equivalent sites Y φ hφ x' y') :
    Equivalent sites Y φ hφ (x+x') (y+y') := by
  intro f hf
  rw [map_add,map_add,_root_.add_apply,_root_.add_apply,h f hf,h' f hf]

theorem sum {ι : Type} {s : Finset ι} {v : ι → N W} {w : ι → N U}
    (h : ∀ i ∈ s, Equivalent sites Y φ hφ (v i) (w i)) :
    Equivalent sites Y φ hφ (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  intro f hf
  rw [map_sum,map_sum,_root_.sum_apply,_root_.sum_apply]
  exact sum_congr rfl fun i hi => h i hi f hf

end Equivalent

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
