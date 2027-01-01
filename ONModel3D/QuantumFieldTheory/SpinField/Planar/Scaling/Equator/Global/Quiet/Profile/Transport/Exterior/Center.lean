module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Observer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized source word costs only the price of the mark, since the
partition function in its wall prediction cancels before estimating the exterior. -/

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

def centerSize (F : Frame) (D : ℝ) := F.extent D + 1

structure Core (F : Frame) (f : Point 2 → ℝ) (X : Observable) (D N : ℝ) : Prop
    extends Test F f X where
  positive : 0 ≤ N
  support : DependsOn (X * F.weight f) (box (centerSize F D) : Set Site)
  price : prediction (X * F.weight f) (centerSize F D) ≤ N * F.mass f

theorem cover (h : ∀ x, D ≤ ‖x‖ → f x = 0) (hρ : 0 < F.ρ) (hl : 1 ≤ F.ρ*exp F.t)
    (hr : F.ρ ≤ D) : F.CoversField f (F.region 0 D) := by
  have he : F.removed D 0 f = f := by
    funext x
    rw [Frame.removed,Frame.position_zero,sub_zero]
    rcases le_total D ‖x‖ with hx|hx
    · rw [h x hx,zero_mul]
    rw [cut_one (hρ.trans_le hr) hx,mul_one]
  exact he ▸ Frame.covers_removed hρ hl hr 0 f

theorem core_of_paid (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hl : 1 ≤ F.ρ*exp F.t) (hf : PositiveSource f B)
    (hs : ∀ x, D ≤ ‖x‖ → f x = 0) (hd : F.ρ ≤ D)
    (hr : d ≤ D) (hx : Paid (F.region 0 d) (F.site f) X N) :
    Core F f X D N := by
  have ht := hx.extend (F.region_mono 0 hr)
  have hc := cover hs hρ hl hd
  have he : F.region 0 D ⊆ box (centerSize F D - 1) := by
    rw [Frame.origin_region,centerSize,Nat.add_sub_cancel,Frame.extent,← mul_assoc]
  refine ⟨⟨hx.bounded,Frame.covered_weight hρ hf.toCompactSource⟩,hx.nonneg,?_,
    Center.paid_wall hν hρ hf hc (Nat.succ_pos _) he ht le_rfl⟩
  have hi := he.trans (Critical.Cut.box_subset (Nat.sub_le _ _))
  intro σ τ eq
  exact congrArg₂ (· * ·) (ht.support (fun x hx => eq x (hi hx)))
    (hc.weight_support hρ hf.integrable (fun x hx => eq x (hi hx)))

theorem Core.remote (h : Core F f X D N) (hR : Center.Remote F.ν p C k n)
    (hc : 0 < C) (hy : Distant F L Y J)
    (hn : n ≤ centerSize F D) (hk : k*centerSize F D ≤ Rigid.Special.Source.Tail.wall F L)
    (hz : 10*((Rigid.Special.Source.Tail.wall F L:ℝ)+Rigid.Special.Source.Tail.wall F L) < ‖z‖) :
    |read F f X (translateMark z Y)| ≤ C*((centerSize F D:ℝ)/(Rigid.Special.Source.Tail.wall F L:ℝ))^p*N*J := by
  have hm : 0 < F.mass f := Rigid.Special.Source.Insertion.mass_pos h.weight
  have hJ := (prediction_nonneg ..).trans hy.price
  have he := hR rfl hy hz hn hk (h.mark.mul h.weight) h.support
  have hd : read F f X (translateMark z Y) =
      Gap.pairing F.ν (X*F.weight f) (translateMark z Y) / F.mass f := by
    unfold read Frame.mean Gap.Pressure.tilted Gap.pairing Frame.mass
    congr 1
    exact integral_congr_ae (.of_forall fun σ => by simp only [Pi.mul_apply]; ring)
  rw [hd,abs_div,abs_of_pos hm,div_le_iff₀ hm]
  exact he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.price
    (by positivity)) hJ).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
