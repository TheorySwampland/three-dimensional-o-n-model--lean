module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Exterior.Finish
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-center Ward identity before changing back from the centrally
punctured background. The wall multiplier remains explicit. -/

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

open Rigid.Special.Source.Flux (field)

variable {D₀ N₀ : ℝ}

theorem central_gate (hS : ∀ x, D₀ ≤ ‖x‖ → f x = 0)
    (hr : D₀+34*u ≤ R) (ht : 0 < b) (ht' : b ≤ R)
    (hz : ∀ x, ‖x‖ ≤ 4*b+34*u → f x = 0) (F : Frame) :
    Gate F f u (box (F.extent R)) (outer F R - outer F b) := by
  have hR := ht.trans_le ht'
  constructor
  · intro x hx z he
    have hh := norm_le_norm_add_norm_sub (F.position z) x
    rw [← dist_eq_norm,dist_comm] at hh
    have h₁ : 4*b ≤ ‖F.position z‖ :=
      le_of_not_gt fun h => hx (hz x (by linarith only [hh,h,he]))
    have h₂ : ‖F.position z‖ ≤ R := by
      rw [dist_eq_norm] at he
      have hs : ‖x‖ < D₀ := lt_of_not_ge (fun h => hx (hS _ h))
      linarith only [norm_le_norm_add_norm_sub x (F.position z),he,hr,hs]
    rw [Pi.sub_apply,outer,outer,cut_one hR h₂,cut_zero ht h₁,sub_zero]
  intro z hi
  have hs : F.extent b ≤ F.extent R := Nat.ceil_mono (by gcongr)
  rw [Pi.sub_apply,outer_support hR hi,outer_support ht (fun h => hi (Cut.box_subset hs h)),sub_zero]

theorem System.center (h : System F g c U u r d L K J A H e)
    (hf : Regular B D M f ω) (ho : Exterior F U D₀ R p C T₀ k n) (hD : 0 ≤ D)
    (hc : Core F f X D₀ N₀) (hS : ∀ x, D₀ ≤ ‖x‖ → f x = 0)
    (hr : D₀+34*u ≤ R) (ht : 0 < b) (ht' : b ≤ R)
    (hz : ∀ x, ‖x‖ ≤ 4*b+34*u → f x = 0)
    (hs : Shield.Separation Z₀ m) (hk : 0 ≤ Z₀)
    (hm : (m:ℝ) ≤ d*exp F.t) (hl : 1 ≤ d*exp F.t) (hd : 10000000*d ≤ b)
    (hp : Paid (F.region 0 d) (F.site f) X N) (i : Fin 3) :
    Bill F f X (F.field (variation F (special i) f ω) -
      (insertionGrid F (special i) u f ω (F.extent R) (outer F R - outer F b) - field F U b i))
      (wardCost g c u F.ρ r d L K J A H e D ((Z₀+1)*N) R F.t +
        exteriorCost C p R D₀ N₀ A T₀) := by
  have hv := h.contact.laws.place
  have hL := ho.unit.trans ho.wide
  have hx : Test F f X := ⟨hp.bounded,Frame.covered_weight hv.smooth hf.source.toCompactSource⟩
  have ha : Mode (special i) D := .inr ⟨i,rfl⟩
  have he := h.equation hf ha hD (by linarith only [ho.spacing.fine]) hL (.inr ⟨i,rfl⟩)
    (hx.inner g.price.free hv.smooth hf.source hs hk hm hl ht ht' hd hp)
    (central_gate hS hr ht ht' hz F)
  rw [boundary_inner F i ht ht'] at he
  have hb := hc.surface ho.screen ho.spacing ho.entries h.tensor
    (by linarith only [hv.aperture.2,ho.large]) hL ho.unit ho.wide
    h.mesh.edge (zero_lt_one.trans_le h.mesh.large) (show Mode (special i) D₀ from .inr ⟨i,rfl⟩)
  rw [speed_special] at hb
  convert he.add hb hx using 1
  change _ = _ + field F U R i
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
