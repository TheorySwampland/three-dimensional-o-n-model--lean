module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Contact.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Visit
import Mathlib.Tactic.Linarith

/-! Specialize the marked prediction bound to a primitive
and the physical tensor. The rate in the primitive may vary
with the sample and is only used through its upper bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Observation.Estimate.Discrete.Common
open Displacement (step)
open Response (mesh mesh_val)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open OrderedPhase.Wick (axisDerivative)
open Insertion (Frame)
open Rigid.Special.WallFilter
open Real (exp)

variable {F : Frame} {n : ℕ} {i : Fin 3} {u K : ℝ} {U : Raw}
open Rigid.Special.Source.Flux (layer_price)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
variable {r : ℕ} {P C H B e : ℝ} {X Y : Observable} {s : Stream i}
open Insertion (Located SensorWall)
open Rigid.Special.Source.Insertion (point_bounded)
open Equator.Peak.Wall (terminal)
open Selection.Speed (error)
open Real
open Filter
variable {ξ L M d J : ℝ} {x : Point 2} {ν : Grid.Law} {V : ℝ → Raw}
variable {b y N : ℝ}

open Primitive (Control)
open Set
variable {g : Control} {a p : ℝ}

def budget (g : Control) (B P : ℝ) := 64^3*B + 64^4*g.cost*P

theorem budget_pos (g : Control) (hB : 0 < B) (hP : 0 < P) : 0 < budget g B P := by
  have := g.cost_pos
  unfold budget
  positivity

theorem Time.prepare (h : Time F u ξ (g.c*M) y)
    (hν : IsFreeBoundaryState betaChi F.ν)
    (hl : Located F.ν U F.t u B) (hB : 0 < B)
    (hV : F.V = vector (spacing F.t) U)
    (hp : Primitive F.ν F.V (exp F.t) M g.c g.cost p a F.A)
    (ha : a ∈ Icc 0 P) (hr : p ∈ Icc 0 1)
    (hw : exp (-(g.c*M)) ≤ u/64) :
    (∃ Q, Count.Prepared (exp F.t) u Q (g.cost*exp (-(g.c*M))) F.A F.defect) ∧
      Insertion.Entries (exp F.t) u (budget g B P * exp y)
        (Count.corrected (spacing F.t) U F.A) := by
  have hM : 0 ≤ g.c*M := by linarith only [h.margin,h.growth]
  have ht : u/64 ≤ exp (g.c*M) :=
    (show u/64 ≤ 1 by linarith only [h.upper]).trans (one_le_exp hM)
  have hd := hl.prepare hν hV hp g.cost_pos.le ha.1 hr ⟨hw,ht⟩
  have he := F.corrected_entries hd hl.price hl.scalar hl.support
  refine ⟨⟨_,hd⟩,he.scalar,he.support,fun i j => (he.price i j).trans ?_⟩
  rw [budget,add_mul]
  have hu : u^(-p) ≤ exp y := by
    refine le_trans ?_ h.inverse
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge h.positive h.upper (neg_le_neg hr.2)
  have hc := g.cost_pos
  exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_exp h.growth))
    (mul_le_mul (mul_le_mul_of_nonneg_left ha.2 (by positivity)) hu
      (Real.rpow_nonneg h.positive.le _) (mul_nonneg (by positivity) (ha.1.trans ha.2)))

theorem symmetric {k : ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) {α κ A D : ℝ} (hp : Parameters α κ) (hA : 0 ≤ A) :
    ∀ᶠ t : ℝ in atTop, ∀ σ, (Selection.Observation.Estimate.Discrete.Change.Coarse.trajectory
      ν k hk D α κ A t σ).IsSymm := by
  filter_upwards [Equator.Peak.Wall.tendsto_terminal.eventually
    (Selection.Network.Eliminate.Origin.Cap.Law.scales hp hA)] with t hs
  exact (Selection.Observation.Estimate.Discrete.Change.reading_data
    (g := reportScale α κ) hν (Grid.Window.standard k hk) (Grid.heights k D) hk
      hs.length hs.depth).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
