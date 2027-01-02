module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inner.Band
import Mathlib.Tactic.Ring

/-! Each bounded annulus contains only finitely many sampled lattice cells. The resulting integral is linear over the full ring of formal directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner

open Critical Network Network.Flow Finset MeasureTheory
open Flow.Mark (Space Book Leg)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open WordJet (Direction testNorm)
open PowerSeries (C coeff)
open scoped Matrix Classical Topology

variable {κ : Type} (F : Frame κ) (N : Tuning κ) (g : Sphere)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4300
variable (n : ℕ) (a : Spacing)
local notation "d₀" => (a.val^3)⁻¹
local notation "v₀" => address a.val 0
local notation "r₀" => band F N g n

def cell : (Site → Direction) →ₗ[Direction] Direction where
  toFun f := PowerSeries.mk fun i => ∫ z in r₀, d₀ * coeff i (f (v₀ z))
  map_add' f h := by
    ext i
    simp only [PowerSeries.coeff_mk,Pi.add_apply,map_add,mul_add]
    exact integral_add
      (integrable F N g n a (fun c => d₀ * coeff i (f c)))
      (integrable F N g n a (fun c => d₀ * coeff i (h c)))
  map_smul' r f := by
    ext i
    simp only [PowerSeries.coeff_mk,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,
      PowerSeries.coeff_mul,Finset.mul_sum]
    have hi (u : ℕ × ℕ) : IntegrableOn
        (fun z => d₀ * (coeff u.1 r * coeff u.2 (f (v₀ z)))) r₀ :=
      integrable F N g n a (fun c => d₀ * (coeff u.1 r * coeff u.2 (f c)))
    rw [integral_finsetSum _ fun u _ => hi u]
    refine sum_congr rfl fun u _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => mul_left_comm _ _ _)

theorem cell_apply (f : Site → Direction) (i : ℕ) :
    coeff i (cell F N g n a f) = ∫ z in r₀, d₀ * coeff i (f (v₀ z)) :=
  PowerSeries.coeff_mk i (fun q => ∫ z in r₀, d₀ * coeff q (f (v₀ z)))

theorem cell_sink (m : ℕ) (f : Site → Direction) :
    cell F N (F.sink n g) m a f = cell F N g (n+m) a f := by
  ext i
  rw [cell_apply,cell_apply,band_sink]

theorem cell_zero (f : Site → Direction) :
    cell F N (F.sink n g) 0 a f = cell F N g n a f := by
  rw [cell_sink,Nat.add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner
end
