module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Bulk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A complete tested lattice bound. Only the cell volume is multiplied by
the number of lattice points in the cutoff, never the unweighted discrepancy. -/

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

structure Bill (F : Frame) (f : Point 2 → ℝ) (X Y : Observable) (K : ℝ) : Prop where
  bounded : IsBoundedObservable Y
  bound : |read F f X Y| ≤ K

theorem Bill.add (h : Bill F f X Y K) (k : Bill F f X Z L) (hx : Test F f X) :
    Bill F f X (Y+Z) (K+L) := by
  refine ⟨h.bounded.add k.bounded,?_⟩
  rw [hx.add h.bounded k.bounded]
  exact (abs_add_le ..).trans (add_le_add h.bound k.bound)

theorem Bill.trans (h : Bill F f X (Y-Z) K) {W : Observable} (k : Bill F f X (Z-W) L)
    (hx : Test F f X) : Bill F f X (Y-W) (K+L) := by
  simpa only [sub_add_sub_cancel] using h.add k hx

theorem Bill.sum (hx : Test F f X) (s : Finset ι) {V : ι → Observable}
    (h : ∀ i, Bill F f X (V i) K) :
    Bill F f X (∑ i ∈ s, V i) (s.card*K) := by
  refine ⟨.finsetSum _ (fun i => (h i).bounded) _,?_⟩
  rw [hx.sum s (fun i => (h i).bounded)]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s := s) (fun i _ => (h i).bound)

theorem Bill.three (hx : Test F f X) {V : Fin 3 → Observable}
    (h : ∀ i, Bill F f X (V i) K) :
    Bill F f X (∑ i, V i) (3*K) := by
  simpa using Bill.sum hx Finset.univ h

theorem Bill.cube (hx : Test F f X) (hl : 1 ≤ L*exp F.t) {V : Site → Observable}
    (h : ∀ w, Bill F f X (V w) (volumeCell F*K)) :
    Bill F f X (∑ w ∈ box (F.extent L), V w) (27*9^3*L^3*K) := by
  have hp : 0 < volumeCell F := by unfold volumeCell; positivity
  have hk := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h 0).bound) hp
  have hb := Bill.sum hx (box (F.extent L)) h
  refine ⟨hb.bounded,hb.bound.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Frame.extent_volume hl) hk

def sheetGrid (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ)
    (I : Finset Site) (χ : Site → ℝ) (U : Raw) :=
  ∑ j, ∑ i, ∑ w ∈ I, χ w • cellTerm F a u f i j w (tensorAt F U i j)

theorem GridPrice.total (h : GridPrice F P U u K J) (hf : Regular B D M f ω)
    (ha : Mode a D) (hd : 0 ≤ D) (hl : 1 ≤ L*exp F.t)
    (hg : Gate F f u (box (F.extent L)) χ) {N : ℝ}
    (ho : Observer F f X u d N) (hud : u ≤ d) :
    Bill F f X (sheet F a u f (box (F.extent L)) χ U -
      sheetGrid F a u f (box (F.extent L)) χ U)
      (3*(3*(27*9^3*L^3*gridFee (F := F) P J u K D N))) := by
  simp only [sheet,sheetGrid,rowIntegral,← Finset.sum_sub_distrib,← smul_sub]
  refine Bill.three ho.toTest fun j => Bill.three ho.toTest fun i =>
    Bill.cube ho.toTest hl fun w => ?_
  exact ⟨(h.bounded hf.source a i j w).smul _,h.cell hf ha hd hg ho hud i j w⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
