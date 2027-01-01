module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Center.Engine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use a smaller central hole for the magnetic point. The outer wall
uses the price on a fixed larger ball, independent of that hole. -/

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

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Insertion (Pricing Rate expense)
open Equator.Quiet.Profile.Price (Exponential Hole)
variable {P : Pricing F.ν B} {q₀ : Hole} {G : Point 2 → ℝ}

open Rigid.Special.Source.Flux (Stage)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {κ : Primitive.Control} {W : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}
    {T N R q p L₀ C₀ J₀ Z₀ A₀ D₀ H₀ : ℝ} {m n k : ℕ}

namespace Engine

variable {E : Engine F B}

theorem Valid.fine (h : Valid E) : Fine F E.g E.d := by
  have hr := h.system.contact.reach
  exact h.system.contact.fine.extend hr.grows hr.small

theorem Valid.test (h : Valid E) (hf : PositiveSource f B) :
    IsBoundedObservable (F.weight f) := Frame.covered_weight h.fine.smooth hf.toCompactSource

theorem Valid.point (h : Valid E) (hf : PositiveSource f B) (hv : E.d ≤ v) (hs : 8*v ≤ 1) :
    Paid (F.region 0 v) (F.site f) (F.point 0) (E.g.cost*v^(-(3/4:ℝ))) := by
  have hp := (h.fine.extend hv hs).point
    (by rw [norm_zero]; exact h.fine.smooth.le : ‖(0:Point 2)‖ ≤ F.ρ) hf 0
  rwa [shift_zero] at hp

def pointFee (E : Engine F B) (v L : ℝ) :=
  pointCost E.g v E.D E.H E.A E.Z +
    (E.markCost v (E.g.cost*E.d^(-(3/4:ℝ))) (E.g.cost*((1/8:ℝ)^(-(3/4:ℝ)))) +
      E.g.price.A*(E.c.second L*E.c.B*E.b^(1/4:ℝ)))

theorem Valid.magnetic (h : Valid E) (hf : Regular B E.D M f ω)
    (hv : 4*E.b+34*E.u ≤ v) (hb : 4096*E.b ≤ v) (hs : 10^8*v ≤ 1)
    (hl : Laws F E.b E.U L E.c) (i : Fin 3) :
    |read F f (F.point 0) (F.field (variation F (special i) f ω)) -
      E.centerAt v f ω i (F.point 0)| ≤ E.pointFee v L := by
  have he := h.active.2.1
  have hd : E.d ≤ v := by linarith only [he,h.inside,hb]
  have ht := h.fine.extend hd (by linarith only [hs,hd,he])
  have hp := point_restore ht hf h.screen h.resolution h.outer.unit hs
    h.system.slope h.system.mesh.edge h.active.2.2 i
  have hg := hf.source.blank F v 0
  have hm := h.point hg le_rfl h.fine.small
  have hn := h.point hg (by linarith only [h.fine.small] : E.d ≤ 1/8) (by norm_num)
  have hy := magnetic_inner (ht.ready.extend ht.space ht.small) hf.source hl hb i
  have hh := h.mark hf hv (by linarith only [h.outer.unit] : 1/8 ≤ E.D) hm hn hl i hy
  unfold pointVariation at hp
  exact (abs_sub_le _ _ _).trans (add_le_add hp hh)

end Engine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
