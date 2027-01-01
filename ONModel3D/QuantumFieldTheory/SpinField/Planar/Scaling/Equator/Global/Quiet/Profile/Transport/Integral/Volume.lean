module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Observer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Motion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrated Ward replacement with one common observation factor. The motion
is needed only within one lattice cell of the physical source. -/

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

theorem near_cell (h : Place F u c) (x : Point 2) :
    dist x (F.position (siteAt F x)) ≤ F.ρ ∧ F.ρ ≤ u := by
  constructor
  · rw [dist_comm]
    refine (F.position_dist x).trans ?_
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    exact h.length
  exact h.square.trans (by nlinarith only [h.aperture.1,h.aperture.2])

theorem difference_zero (a : Velocity) (u : ℝ) (ω : Point 2 → ℝ) (U : Raw)
    (hx : f x = 0) (hz : f (F.position (siteAt F x)) = 0) :
    localDifference F a u f ω U x = 0 := by
  simp only [localDifference,hx,counter_zero F a u ω hz,zero_smul,sub_zero]

theorem difference_off (h : Regular B D M f ω) (ha : Place F u c)
    (a : Velocity) (U : Raw) (x : Point 2) (hx : D+1 < ‖x‖) :
    localDifference F a u f ω U x = 0 := by
  have hn := norm_le_norm_add_norm_sub (F.position (siteAt F x)) x
  rw [← dist_eq_norm,dist_comm] at hn
  obtain ⟨he,hr⟩ := near_cell ha x
  exact difference_zero a u ω U (h.support _ (by linarith only [hx]))
    (h.support _ (by linarith only [hx,hn,he,hr,ha.aperture.2]))

variable {J N : ℝ}

def localCost (g : Gauge ν B) (c : Costs ν) (L K J H D u ρ r d : ℝ) :=
  replacementFee g c L K J (motionCost D) H D u ρ r d

theorem cost_point (h : Contact F g c U u r d L K) (hb : Fine F g (u/128))
    (hf : Regular B D M f ω) (hd : 0 ≤ D)
    (ht : Insertion.Entries (exp F.t) (u/128) J (Count.corrected (spacing F.t) U F.A))
    (hs : Slope F.ν H) (ha : Mode a D) (hx : ‖x‖ ≤ D+1) :
    Paid (F.region (siteAt F x) d) (F.site f) (localDifference F a u f ω U x)
      (localCost g c L K J H D u F.ρ r d) := by
  let z := siteAt F x
  obtain ⟨he,hr⟩ := near_cell h.laws.place x
  rw [dist_eq_norm] at he
  have hu := h.laws.place.aperture.2
  have hy : ‖F.position z‖ ≤ D+2 :=
    (norm_le_norm_add_norm_sub x _).trans ((add_le_add hx he).trans
      (by linarith only [hr,hu]))
  have hm := ha.motion (by linarith only : D ≤ D+36) (by linarith only [hd]) he
    (hy.trans (by linarith only)) (by rw [sub_add_cancel]; linarith only [hx])
  have hp := replace h hb hf hd he ht hm hs (ha.near hd hu hy)
  dsimp only at hp
  rw [sub_add_cancel] at hp
  exact hp

theorem cost_integral (h : Contact F g c U u r d L K) (hb : Fine F g (u/128))
    (hf : Regular B D M f ω) (hd : 0 ≤ D)
    (ht : Insertion.Entries (exp F.t) (u/128) J (Count.corrected (spacing F.t) U F.A))
    (hs : Slope F.ν H) (ha : Mode a D) (ho : Observer F f X u d N)
    (hg : Gate F f u I χ) :
    |read F f X (F.field (variation F a f ω) - (sheet F a u f I χ U - charge F a u f ω I))| ≤
      N * localCost g c L K J H D u F.ρ r d * (2*(D+1))^3 := by
  have hp := h.laws.place
  have hu := hp.aperture.1
  have hi := integrate_difference hf ho.toTest g.price.free hp.smooth hu hp.fine hg
    (fun i j => (ht.scalar i j).bounded) a
  refine hi.bound (by positivity) (difference_off hf hp a U) ?_
  intro x hx
  have he := cost_point h hb hf hd ht hs ha hx
  by_cases hz : Active F f u (siteAt F x)
  · exact ho.bound _ hz he
  obtain ⟨hv,hr⟩ := near_cell hp x
  have h₁ : f x = 0 := Classical.byContradiction fun hn =>
    hz ⟨x,hn,by linarith only [hv,hr,hu]⟩
  have h₂ : f (F.position (siteAt F x)) = 0 := Classical.byContradiction fun hn =>
    hz ⟨_,hn,by rw [dist_self]; positivity⟩
  rw [difference_zero a u ω U h₁ h₂,read_zero,abs_zero]
  exact mul_nonneg ho.nonneg he.nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
