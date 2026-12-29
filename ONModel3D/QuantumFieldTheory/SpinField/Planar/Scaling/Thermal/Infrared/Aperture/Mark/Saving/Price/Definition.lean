module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Exposure

/-! The price after restoring both prefixes. With one mark the
two free endpoints need not be distinct. The two roots may always
coincide because they are in different copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Price

open NonGaussian Bridge Bridge.Arm
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Dipole.Label (Far)
open NonGaussian.Qualification (amplitude)
open NonGaussian.Threshold (betaChi_pos axial)
open Current.Twist.Row.Aperture.Saving.Forward (kernel output)

open Thermal.Length
variable {τ : Length.Band}

structure Prices (τ : Length.Band) (Λ : Finset Site) (r s : ℕ) (C : ℝ) : Prop where
  one : ∀ x y a b u v : ↥Λ,
    [x.val,a.val,b.val].Pairwise (Far s) → [y.val,a.val,b.val].Pairwise (Far s) →
    (∀ t ∈ [x.val,y.val,a.val,b.val], Far s u.val t) →
    (∀ t ∈ [x.val,y.val,a.val,b.val], Far s v.val t) →
    ∀ (i j : ↥Λ) (R : List ↥Λ), [a,b,u,v].Perm (i::j::R) →
    kernel (freeGraph (in_band τ.property).1.le Λ) 1 (output (x,x) [i,j] [a,a,u,v]) *
      kernel (freeGraph (in_band τ.property).1.le Λ) 1 (output (y,y) [b] (i::j::[a])) ≤
      C * amplitude (XY.freeState τ) (r/4)^3 * axial (XY.freeState τ) r * (axial (XY.freeState τ) r + twoPoint (XY.freeState τ) (u.val-v.val))
  two : ∀ x y a b c d : ↥Λ,
    [x.val,a.val,b.val,c.val,d.val].Pairwise (Far s) →
    [y.val,a.val,b.val,c.val,d.val].Pairwise (Far s) →
    ∀ (i j : ↥Λ) (R : List ↥Λ), [a,b,c,d].Perm (i::j::R) →
    kernel (freeGraph (in_band τ.property).1.le Λ) 1 (output (x,x) [i,j] [a,a,c,c]) *
      kernel (freeGraph (in_band τ.property).1.le Λ) 1 (output (y,y) [b,d] (i::j::[a,c])) ≤
      C * amplitude (XY.freeState τ) (r/4)^4 * axial (XY.freeState τ) r^2

def bill (τ : Length.Band) (x : Site) (P N : List Site) := Dipole.corr (XY.freeState τ) (output (x,x) P N)

theorem transfer (τ : Length.Band) {Λ : Finset Site} (x : ↥Λ) (P N : List ↥Λ) :
    kernel (freeGraph (in_band τ.property).1.le Λ) 1 (output (x,x) P N) ≤
      bill τ x.val (P.map Subtype.val) (N.map Subtype.val) := by
  rw [kernel,Bridge.Graph.weaken_one]
  refine (Scaling.Thermal.Length.Return.free_charge (in_band τ.property).1.le _).trans_eq ?_
  simp only [bill,output,Current.Twist.Row.Aperture.Saving.Forward.tips,map_div,map_mul,relabel_labels,relabel_evaluation]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Price
end
