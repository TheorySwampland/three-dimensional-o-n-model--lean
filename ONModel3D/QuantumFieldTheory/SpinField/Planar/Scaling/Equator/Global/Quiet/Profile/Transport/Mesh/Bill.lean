module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Silent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Volume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One common price for the full cell discrepancy after testing against
a distant mark. The velocity bound uses the source support only. -/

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

open Equator.Quiet.Profile.Price (Exponential envelope Hole)
open Insertion (Pricing expense)
variable {P : Pricing F.ν B} {G : Point 2 → ℝ} {q₀ : Hole}

open Rigid.Special.Source.Deformation (field_scale)
open Selection.Observation.Estimate.Discrete (diff)
open Current.Lattice.Sector (box_real)

structure GridPrice (F : Frame) {B : ℝ} (P : Pricing F.ν B) (U : Raw)
    (u K J : ℝ) : Prop where
  mesh : Mesh F u K
  ready : F.Ready P (u/128)
  small : 8*u ≤ 1
  tensor : Insertion.Entries (exp F.t) (u/128) J (Count.corrected (spacing F.t) U F.A)

def tensorAt (F : Frame) (U : Raw) (i j : Fin 3) := Count.corrected (spacing F.t) U F.A i j

theorem GridPrice.positive (h : GridPrice F P U u K J) : 0 < u := by
  linarith only [h.ready.positive]

theorem GridPrice.price (h : GridPrice F P U u K J) (hf : PositiveSource f B)
    (i j : Fin 3) (w : Site) (hz : ‖z‖ ≤ 1) :
    Paid (F.region w u) (F.site f)
      (shiftError F u w z f (translateMark w (tensorAt F U i j))) (meshFee (F := F) P J u K) :=
  h.mesh.price h.ready h.small hf h.tensor i j w hz

theorem GridPrice.bounded (h : GridPrice F P U u K J) (hf : PositiveSource f B)
    (a : Velocity) (i j : Fin 3) (w : Site) :
    IsBoundedObservable (cellGap F a u f i j w (tensorAt F U i j)) := by
  rw [cellGap_eq h.ready.smooth hf.toCompactSource]
  have he : ‖-step i‖ ≤ 1 := by rw [norm_neg]; exact step_norm i
  exact (((h.price hf i j w (step_norm i)).bounded.smul _).sub
    ((h.price hf i j w he).bounded.smul _)).smul _

theorem Mode.active (ha : Mode a D) (hd : 0 ≤ D) (hf : Regular B D M f ω)
    (hu : u ≤ 1) (hl : 128 ≤ u*exp F.t) (hw : Active F f u w)
    (j : Fin 3) (hz : ‖z‖ ≤ 1) :
    |speedAt F a j (w+z)| ≤ motionCost D := by
  obtain ⟨x,hx,he⟩ := hw
  have hn : ‖x‖ < D := lt_of_not_ge (fun hh => hx (hf.support x hh))
  have h₁ := norm_le_norm_add_norm_sub x (F.position w)
  rw [← dist_eq_norm] at h₁
  unfold speedAt motionCost
  rw [Frame.position_add]
  refine ha.value (by linarith only) (by linarith only [hd]) ((norm_add_le ..).trans ?_) j
  linarith only [mesh_shift F hz,mesh_le hl,hu,he,hn,h₁]

variable {N : ℝ}

def gridFee (P : Pricing F.ν B) (J u K D N : ℝ) :=
  N * (exp F.t * motionCost D * meshFee (F := F) P J u K)

theorem GridPrice.cell (h : GridPrice F P U u K J) (hf : Regular B D M f ω)
    (ha : Mode a D) (hd : 0 ≤ D) (hg : Gate F f u I χ)
    (ho : Observer F f X u d N) (hud : u ≤ d) (i j : Fin 3) (w : Site) :
    |read F f X (χ w • cellGap F a u f i j w (tensorAt F U i j))| ≤
      volumeCell F * gridFee (F := F) P J u K D N := by
  have hp := h.price hf.source i j w (step_norm i)
  by_cases hw : Active F f u w
  · have he : ‖-step i‖ ≤ 1 := by rw [norm_neg]; exact step_norm i
    have hv {t : Site} (hh : ‖t‖ ≤ 1) := ha.active hd hf (by linarith only [h.small])
      h.mesh.fine hw j hh
    have hn := hv he
    rw [← sub_eq_add_neg] at hn
    have ht := ((paid_scale hp (hv (step_norm i))).sub
      (paid_scale (h.price hf.source i j w he) hn)).smul (volumeCell F * (exp F.t/2))
    obtain ⟨x,hx,hm⟩ := hw
    rw [hg.active x hx w hm,one_smul,cellGap_eq h.ready.smooth hf.source.toCompactSource]
    refine (ho.bound _ ⟨x,hx,hm⟩ (ht.extend (F.region_mono w hud))).trans_eq ?_
    rw [abs_of_pos (by unfold volumeCell; positivity : 0 < volumeCell F * (exp F.t/2))]
    unfold gridFee
    ring
  rw [cellGap_zero h.ready.smooth hf.source.toCompactSource h.positive h.mesh.fine hw,
    smul_zero,read_zero,abs_zero]
  have h₁ := hp.nonneg
  have h₂ := ho.nonneg
  unfold gridFee motionCost volumeCell
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
