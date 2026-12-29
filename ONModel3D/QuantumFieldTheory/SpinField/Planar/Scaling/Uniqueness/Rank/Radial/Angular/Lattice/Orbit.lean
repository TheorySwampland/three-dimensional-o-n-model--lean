module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Paired
import Mathlib.Tactic.NormNum

/-! # The independent pair law along an insertion orbit

Each step transports the previously certified reading by the same
probe on both copies. At an insertion, the polynomial for the new
sites multiplies that transported reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Critical.Interaction Stress.Insertion.Radial
open Thermal.Dose.Leg (Geometry)
open Thermal.Dose
open Level (Orbit)

variable {K : Kernel 2} {Δ α s : ℝ} {ν : Thermal.Bond.State}

theorem Certified.insert (r : Mesh ν K Δ α) (p : Profile K Δ) (hu : Δ ≤ 3/4)
    (hs : UnitRadius s) (W : Window s) {κ : Location → ℝ} (hκ : Continuous κ)
    (t : ℝ) {v : Copies K Δ} (hv : Certified α v) :
    Certified α (p.insertion hu W hκ t v) := by
  exact Certified.transform (p.insertion hu W hκ t) (Probe.shrink hs)
    ((Zone.ofWindow W).multiplier r.lower r.upper (hκ.comp continuous_subtypeVal) t)
    ((Zone.ofWindow W).square_multiplier r.lower r.upper (hκ.comp continuous_subtypeVal) t)
    (fun Q => Q.expansion r p hs W hκ hu t) hv

theorem orbit_certified (r : Mesh ν K Δ α) (p : Profile K Δ) (hu : Δ ≤ 3/4)
    (h : ∀ v, Initial.Root K Δ v → Certified α v)
    {v : Copies K Δ} (hv : Orbit p hu (Initial.roots K Δ) v) : Certified α v := by
  induction hv with
  | seed v hv => exact h v hv
  | heat _ hs _ _ ih => exact Certified.heat r p.geometry hs ih
  | turn i _ _ ih => exact Certified.turn r p.geometry i ih
  | insert hl hr W hκ _ t _ _ ih =>
    exact Certified.insert r p hu ⟨hl,hr.le.trans (by norm_num)⟩ W hκ t ih

theorem orbit (r : Mesh ν K Δ α) (p : Profile K Δ) (hu : Δ ≤ 3/4)
    (h : ∀ v, Initial.Root K Δ v → Certified α v) : Paired p hu :=
  fun _ hx _ hy => Certified.pair r p.geometry (orbit_certified r p hu h hx)
    (orbit_certified r p hu h hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
