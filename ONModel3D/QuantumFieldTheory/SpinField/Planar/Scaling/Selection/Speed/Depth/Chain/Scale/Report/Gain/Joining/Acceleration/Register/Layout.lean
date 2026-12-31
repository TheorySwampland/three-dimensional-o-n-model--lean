module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Layout


/-! The concrete graph layout for a packet, with the same registration
for all letter assignments and any enumeration of the inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Critical (Spacing)
open Network Network.Flow
open Network.Flow.Slot (scale scale_lattice scale_le_one)

variable {κ : Type} {F : Frame κ} {a : ℕ}

def layout (g : Geometry m H r u δ) (h : Packet H D)
    (hb : ∃ p : ℤ, (width m:ℝ)⁻¹ = F.period^p) (ha : (scale F a).val*u ≤ r*δ/10)
    (P : Fin n → Finset Site) (hi : Function.Injective P) (hp : ∀ i, P i ∈ D) :
    Support.Layout F u (r*(1/2+δ)) r r (fun i => source m H D (P i)) (output m D) where
  center i := origin m H r D (P i)
  scale i := zoom F a m H D (P i)
  small _ := zoom_small _ _ _ _ _ _
  period _ := zoom_period hb _ _ _ _
  inside i _ hx := position_inside g h ha (hp i) hx
  apart i j hij _ hx _ hy := position_apart g h ha (hp i) (hp j)
    (fun he => hij (hi he)) hx hy

theorem layout_center (g : Geometry m H r u δ) (h : Packet H D)
    (hb : ∃ p : ℤ, (width m:ℝ)⁻¹ = F.period^p) (ha : (scale F a).val*u ≤ r*δ/10)
    (P : Fin n → Finset Site) (hi : Function.Injective P) (hp : ∀ i, P i ∈ D) (i : Fin n)
    (hx : x ∈ source m H D (P i)) :
    ∃ z ∈ P i, (layout g h hb ha P hi hp).atSite i x = fine m r z :=
  position_eq (h.connected _ (hp i)) hx F a r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
