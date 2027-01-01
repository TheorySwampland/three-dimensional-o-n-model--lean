module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Exterior.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sum.Equation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb the outer traction using the true normalized source word. Only the
inner flux remains, and it is present precisely when the inner gate is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Rigid.Special.Source.Tail (Center Distant wall)
open Rigid.Special.WallFilter (Reading)
open Insertion (Entries Edge)
variable {p C J N : ℝ} {m k n : ℕ} {T : Count.Table}
variable {R Z₀ ε T₀ : ℝ}

structure Exterior (F : Frame) (U : Raw) (D R p C J : ℝ) (k n : ℕ) : Prop where
  screen : Screening F.ν p C k n
  spacing : Distance F R D k n
  entries : Outer F R J (Count.corrected (Selection.Speed.spacing F.t) U F.A)
  unit : 1 ≤ D
  wide : D ≤ R
  large : 2 ≤ R

theorem System.exterior (h : System F g c U u r d L K J A H e)
    (hf : Regular B D M f ω) (ha : Mode a D)
    (ho : Exterior F U D R p C T₀ k n) (hp : Paid (F.region 0 d) (F.site f) X N) :
    Bill F f X (Transport.surface F R U (speedAt F a))
      (exteriorCost C p R D N A T₀) := by
  have hv := h.contact.laws.place
  have hu := hv.aperture.2
  have hr : d ≤ D := by linarith only [h.contact.reach.small,ho.unit]
  have hρ : F.ρ ≤ D := by
    have hb := h.fine.ready
    linarith only [hb.radius,hb.room,h.fine.space,hu,ho.unit]
  have hh := core_of_paid g.price.free hv.smooth hv.length hf.source hf.support hρ hr hp
  exact hh.surface ho.screen ho.spacing ho.entries h.tensor
    (by linarith only [hu,ho.large]) (ho.unit.trans ho.wide) ho.unit ho.wide
    h.mesh.edge (zero_lt_one.trans_le h.mesh.large) ha

def finiteCost (g : Gauge ν B) (c : Costs ν) (u ρ r d L K J A H e D N R t p C T₀ : ℝ) :=
  wardCost g c u ρ r d L K J A H e D N R t + exteriorCost C p R D N A T₀

theorem paid_unit (F : Frame) (f : Point 2 → ℝ) (d : ℝ) :
    Paid (F.region 0 d) (F.site f) 1 1 := by
  have hx := Frame.Clear.one F d 0
  exact Paid.direct hx.bounded (fun _ _ _ => rfl)
    (fun _ _ => Price.mean_abs_le _ _ hx.bounded hx.price)

theorem System.whole (h : System F g c U u r d L K J A H e)
    (hf : Regular B D M f ω) (ha : Mode a D)
    (ho : Exterior F U D R p C T₀ k n) (hr : D+34*u ≤ R) :
    Bill F f 1 (F.field (variation F a f ω) -
      insertionGrid F a u f ω (F.extent R) (outer F R))
      (finiteCost g c u F.ρ r d L K J A H e D 1 R F.t p C T₀) := by
  have hv := h.contact.laws.place
  have hh := zero_lt_one.trans_le ho.unit
  have hl := ho.unit.trans ho.wide
  have hR := zero_lt_one.trans_le hl
  have hp := paid_unit F f d
  have hx : Test F f 1 := ⟨hp.bounded,Frame.covered_weight hv.smooth hf.source.toCompactSource⟩
  have hm : Mode a R := by
    rcases ha with ⟨o,rfl,hh⟩ | ⟨i,rfl⟩
    · exact .inl ⟨o,rfl,hh.trans ho.wide⟩
    exact .inr ⟨i,rfl⟩
  have he := h.equation hf ha hh.le (by linarith only [ho.spacing.fine]) hl hm
    (hx.unmarked g.price.free hv.smooth hf.source d R) (outer_gate hf F hR hr)
  rw [boundary_outer F a hR le_rfl] at he
  have hb := he.add (h.exterior hf ha ho hp) hx
  rw [← sub_sub,sub_add_cancel] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
