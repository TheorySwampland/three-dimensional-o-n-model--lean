module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Rotation.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Contact.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exponential visit margin supplies all integer wall
thresholds. Use the common primitive at all rates to avoid
an inverse power of the aperture in the tensor budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open QFTInfra.Foundation (Point)
open Insertion (Frame Entries Rate Edge SensorWall)
open Rigid.Special.WallFilter
open Rigid.Special.WallFilter.Lattice (pair)
open Rigid.Special.Source.Flux (position_cubic clip_cubic sites_add)
open Mesh.Grid.Cube (sites direction_unit)
open Selection.Observation.Estimate.Single (spin gain)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Real (exp)

variable {F : Frame} {ν : State} {u P K H L α C : ℝ} {U : Raw}
    {i j : Fin 3} {X : Observable}
open Rigid.Special.Source.Flux (layer_price layer_support speed speed_bound)
open Rigid.Special.Source.Insertion (point_bounded)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open Real Set
variable {v D B N : ℝ} {x : Point 2} {r : ℕ} {Y : Observable}

open Primitive (Control)
open Insertion (Located)
variable {g : Control} {ξ M y : ℝ} {c : Costs F.ν}

def Costs.start (c : Costs ν) := max (2*c.N) (128*c.threshold)

theorem Time.place (h : Time F u ξ (g.c*M) y)
    (hL : c.start ≤ exp y) (hR : 128 ≤ u*exp F.t) : Place F u c := by
  have ht : 2*y ≤ F.t := by linarith only [h.margin,h.report,h.time,h.growth]
  have he : 1 ≤ F.ρ * exp F.t := by
    have hh := mul_le_mul_of_nonneg_right h.lattice (exp_pos F.t).le
    rwa [← exp_add,neg_add_cancel,exp_zero] at hh
  have hs : exp y ≤ u*exp F.t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.hole (exp_pos F.t).le)
    rw [← exp_add,exp_le_exp]
    linarith
  have hh : (c.threshold:ℝ) ≤ Count.inner (exp F.t) u := by
    linarith only [(max_le_iff.mp hL).2,hs,(Count.inner_bounds hR).2.2]
  exact ⟨by linarith only [ht,h.growth],⟨h.positive,h.upper⟩,hR,h.smooth,he,
    by linarith only [h.cover (max_le_iff.mp hL).1],
    by rw [h.width]; exact pow_le_pow_left₀ (exp_pos _).le h.hole _,Nat.cast_le.mp hh⟩

theorem laws (hν : IsFreeBoundaryState betaChi F.ν)
    (ht : Time F u ξ (g.c*M) y) (hL : c.start ≤ exp y)
    (hl : Located F.ν U F.t u B) (hB : 0 < B) (hK : 0 < K)
    (hV : F.V = vector (spacing F.t) U) (hs : ∀ σ, (U σ).IsSymm)
    {a : ℝ → ℝ}
    (hp : ∀ r ∈ Ioc 0 g.c, Primitive F.ν F.V (exp F.t) M g.c g.cost r (a r) F.A)
    (ha : ∀ r ∈ Ioc 0 g.c, a r ∈ Icc 0 K)
    (hw : exp (-(g.c*M)) ≤ u/64) :
    Laws F u U (Insertion.total g B K) c := by
  have hm : 0 ≤ g.c*M := by linarith only [ht.margin,ht.growth]
  have hu : u/64 ≤ exp (g.c*M) :=
    (show u/64 ≤ 1 by linarith only [ht.upper]).trans (one_le_exp hm)
  have he := hl.entries hν hV hp ha ⟨hw,hu⟩
  have hc := g.cost_pos
  have hv : Polar F.V := hV.symm ▸ hl.polar
  have hA := (hp g.c ⟨g.rate,le_rfl⟩).scalar
  exact ⟨ht.place hL hl.room,he,by unfold Insertion.total; positivity,hV,
    hv.add ((hA.grad (exp F.t)).smul _),hl.trace,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
