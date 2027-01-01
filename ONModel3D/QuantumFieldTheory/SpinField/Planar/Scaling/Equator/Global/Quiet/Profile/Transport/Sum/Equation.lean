module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sum.Defect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite Ward equation with an arbitrary compact gate and a fixed mark.
All remaining prices are explicit in the physical apertures. -/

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

open Selection.Observation.Estimate.Discrete (diff vector tensor)
open Rigid.Special.WallFilter (grad)
open Rigid.Special.WallFilter.Lattice (pair pair_sum diff_support)
open QFTInfra.LatticeMaximalCorrelation (shift_sum shift_smul)
variable {n : ℕ} {σ : SpinConfiguration 2}

open Insertion (Pricing)
variable {P : Pricing F.ν B} {N J : ℝ}

structure System (F : Frame) {B : ℝ} (g : Gauge F.ν B) (c : Costs F.ν)
    (U : Raw) (u r d L K J A H e : ℝ) : Prop where
  contact : Contact F g c U u r d L K
  fine : Fine F g (u/128)
  tensor : Insertion.Entries (exp F.t) (u/128) J (Count.corrected (spacing F.t) U F.A)
  mesh : Mesh F u A
  slope : Slope F.ν H
  defect : Count.Prepared (exp F.t) u L e F.A F.defect

def wardCost (g : Gauge ν B) (c : Costs ν) (u ρ r d L K J A H e D N R t : ℝ) :=
  N * localCost g c L K J H D u ρ r d * (2*(D+1))^3 +
  3*(3*(27*9^3*R^3*(N*(exp t * motionCost D *
    (g.price.A*(J/(u/128)^3)*(((4*(A/u*(1/exp t)))^2+(4*(A/u*(1/exp t)))^2)*
      (g.price.C+g.price.C))))))) +
  3*(27*9^3*R^3*(10*(9*R)^2*(N*(g.price.A*e))))

variable {R : ℝ}

theorem System.equation (h : System F g c U u r d L K J A H e)
    (hf : Regular B D M f ω) (ha : Mode a D) (hd : 0 ≤ D)
    (hr : 1 ≤ R*exp F.t) (hR : 1 ≤ R) (hD : Mode a R)
    (ho : Reader F f χ X d N) (hg : Gate F f u (box (F.extent R)) χ) :
    Bill F f X (F.field (variation F a f ω) -
      (insertionGrid F a u f ω (F.extent R) χ + boundary F a (F.extent R) χ U))
      (wardCost g c u F.ρ r d L K J A H e D N R F.t) := by
  have hl := h.contact.laws
  have hv := hl.place
  have hu := hv.aperture.1
  have hud := (c.needed_le hu h.contact.reach.space).2.trans h.contact.reach.grows
  have hs : 8*u ≤ 1 := (mul_le_mul_of_nonneg_left hud (by norm_num)).trans h.contact.reach.small
  have hb := h.fine.ready.extend h.fine.space h.fine.small
  have hp : GridPrice F g.price U u A J := ⟨h.mesh,hb,hs,h.tensor⟩
  have hx := ho.observer hg
  have h₁ := integrate_difference hf ho.toTest g.price.free hv.smooth hu hv.fine hg
    (fun i j => (h.tensor.scalar i j).bounded) a
  have h₂ := cost_integral h.contact h.fine hf hd h.tensor h.slope ha hx hg
  have h₃ := hp.total hf ha hd hr hg hx hud
  have h₄ := vector_bound h.defect (hb.extend (by linarith only [hu]) hs) hf.source hD
    hr hR le_rfl ho hg hud
  have hh := ((Bill.mk h₁.whole h₂).add h₃ ho.toTest).add h₄ ho.toTest
  have he := inserted hg hu hv.fine hl.vector_eq hl.trace hl.symmetric a ω
  rw [show sheetGrid F a u f (box (F.extent R)) χ U = _ from sub_eq_iff_eq_add.mp he] at hh
  convert hh using 1
  · abel
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
