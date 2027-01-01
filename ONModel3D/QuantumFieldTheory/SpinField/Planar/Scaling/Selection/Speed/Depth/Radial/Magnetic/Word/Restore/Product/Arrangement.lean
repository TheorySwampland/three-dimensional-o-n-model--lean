module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Recovery
import Mathlib.Tactic.Linarith

/-! Translate all sphere supports to the actual center before asking for rare letter readings. One position is used for each retained radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical (Spacing)
open Reference
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open SiteData (shadow)
open Meet.Marker (word Second)
open scoped Classical

variable {μ : FieldLaw 2} {X Y Z W : Field 2 → ℝ}
    {x y : Point 2} {r R D C δ : ℝ}

open Network.Diagram (radius_triangle radius_distance_comm)

variable {t : ℝ} {j n : ℕ}
open Recovery.Letter
open SiteData (motif motif_measurable motif_le local_motif shadow_le Budget)
variable {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)} {b : ℝ}
open Meet.Marker (mix portions)
open Meet.Calibration (normalized)
open SiteData (point unit)
open Real
variable {I : Type} {m g : ℕ} {a : I → Signal.Mark} {z : I → Point 2}
    {r₀ : Spacing} {D₀ u : I → ℝ} {ℓ B : ℝ}

open Chain.Scale.Report.Gain.Joining

variable {η ρ : ℝ} {p : I → Spot} {d : I → ℕ}

abbrev Position (d : I → ℕ) := Σ i : I, Fin (d i)

def strip (z : Point 2) (R : ℝ) : Set (Point 2) :=
  {x | R/4 < radius (x-z) ∧ radius (x-z) < 5*R/4}

def strips (z : I → Point 2) (R : I → ℝ) (t : ℝ) (d : I → ℕ) (k : Position d) :=
  strip (z k.1) (R k.1 / t ^ k.2.val)

theorem Spot.strip_contains (p : Spot) (ht : 4 ≤ t) (j : ℕ) :
    p.shell t j ⊆ strip p.x (p.size t j) := by
  intro z hz
  have hd := radius_triangle z (p.origin j) p.x
  rw [radius_distance_comm (p.origin j) p.x] at hd
  constructor <;> linarith! only [hz.1,hz.2,hd,radius_triangle z p.x (p.origin j),
    p.size_pos ht j,p.close ht j]

theorem Wide.centers (hp : Wide p) (i k : I) (hi : i ≠ k) :
    15 * ((p i).R + (p k).R) ≤ radius ((p i).x - (p k).x) := by
  have hh := radius_triangle (p i).y (p i).x (p k).y
  rw [radius_distance_comm (p i).y (p i).x] at hh
  linarith! only [hh,radius_triangle (p i).x (p k).x (p k).y,hp i k hi,
    (p i).near,(p k).near,(p i).start,(p k).start]

variable [Fintype I]

theorem position_product {Ω : Type} (e : I → ℕ → Ω → ℝ) (d : I → ℕ) (ω : Ω) :
    (∏ k : Position d, e k.1 k.2.val ω) = portions e d ω := by
  rw [Fintype.prod_sigma,portions]
  exact prod_congr rfl fun i _ => Fin.prod_univ_eq_prod_range (fun j => e i j ω) (d i)

theorem position_count (d : I → ℕ) : Fintype.card (Position d) = ∑ i, d i := by
  simp only [Position,Fintype.card_sigma,Fintype.card_fin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
