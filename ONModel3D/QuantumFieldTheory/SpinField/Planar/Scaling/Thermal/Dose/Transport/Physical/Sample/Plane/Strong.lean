module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.System
import Mathlib.Tactic.Positivity

/-! Exterior estimates and local approximation of nonnegative waves also
give strong plane convergence for signed readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample

open Filter MeasureTheory StatisticalMechanics
open Thermal.Exclusion
open Exclusion.Wall (vacuum)
open Exclusion.Detection
open Stress.Fixed (Observable IsBoundedObservable prediction)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

open Wall.Separation.Patch.Density (part part_nonneg part_cost)
open Selection.Threshold (Fiber)
open Mixing (borel borel_pow transition transition_bound)
open Positive.Cross (Frame Space wave)
open Thermal.Exclusion.Delete.Exterior (Motion System radius_limit time_order plate_limit)
open Stress.Fixed.Construction.Displacement (coord_le)

variable {ι : Type*} {l : Filter ι} {P : Fiber} {C : Frame P l}

/-- A sequence on the lattice planes converges to a vector in norm. -/
@[expose] def Strong (C : Frame P l) (X : ι → Space) (x : P.E) : Prop :=
  Tendsto (fun i => dist (X i) (C.lift i x)) l (𝓝 0)

namespace Strong

variable {X Y : ι → Space} {x y : P.E}

theorem norm (h : Strong C X x) : Tendsto (fun i => ‖X i‖) l (𝓝 ‖x‖) := by
  refine (C.norm x).congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  rw [dist_comm,Real.dist_eq,dist_eq_norm]
  exact abs_norm_sub_norm_le ..

theorem pair (hx : Strong C X x) (hy : Strong C Y y) :
    Tendsto (fun i => ⟪X i,Y i⟫_ℝ) l (𝓝 ⟪x,y⟫_ℝ) := by
  have h₁ := Positive.Cross.inner_move (C.product x y) hx (C.norm y)
  have h₂ : Tendsto (fun i => ⟪C.lift i y,X i⟫_ℝ) l (𝓝 ⟪x,y⟫_ℝ) :=
    h₁.congr fun _ => real_inner_comm ..
  exact (Positive.Cross.inner_move h₂ hy hx.norm).congr fun _ => real_inner_comm ..

theorem unique [l.NeBot] (hx : Strong C X x) (hy : Strong C X y) : x = y := by
  refine ext_inner_right ℝ fun z => ?_
  have hz : Strong C (fun i => C.lift i z) z := by
    simp only [Strong,dist_self]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (hx.pair hz) (hy.pair hz)

theorem advance {Z : ι → Observable} {p q : ι → ℕ}
    (hx : Strong C (fun i => borel (p i) (Z i)) x)
    (hs : ∀ᶠ i in l, IsBoundedObservable (Z i) ∧ DependsOn (Z i) (box (p i) : Set Site))
    (hp : ∀ᶠ i in l, p i ≤ q i)
    (ha : Mixing.Advances C C (fun i => q i - p i) x y) :
    Strong C (fun i => borel (q i) (Z i)) y := by
  have ht := Tendsto.add hx ha
  rw [add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hs,hp] with i hi hn
  have hh : DependsOn (Z i) (Stiffness.Markov.lower 2 (p i:ℤ)) :=
    hi.2.mono fun _ hy => (coord_le hy 2).2
  have he := borel_pow hi.1 hh (q i-p i)
  rw [Nat.add_sub_of_le hn] at he
  rw [he]
  exact (dist_triangle _ _ _).trans (add_le_add (Positive.heat_le transition_bound _ _ _) le_rfl)

end Strong

theorem approximate_signed {X : ι → Observable} {r p : ι → ℕ} {B : ℝ} (h : Mixing.Local C r p)
    (hr : ∀ᶠ i in l, 0 < r i ∧ r i ≤ p i) (hb : 0 < B)
    (hx : ∀ᶠ i in l, IsBoundedObservable (X i) ∧ DependsOn (X i) (box (r i-1) : Set Site) ∧
      prediction (X i) (r i) ≤ B) :
    Mixing.Approximable C (fun i => borel (p i) (X i)) := by
  have ha (e : Bool) : Mixing.Approximable C (fun i => wave (p i) (part (r i) (X i) e)) := by
    refine h (fun i => part (r i) (X i) e) B hb ?_
    filter_upwards [hx,hr] with i hi hi'
    obtain ⟨hh,hw⟩ := part_cost hi'.1 hi.1 hi.2.1 e
    exact ⟨hh,part_nonneg _ _ e,hw.trans hi.2.2⟩
  intro ε hε
  obtain ⟨x,hx'⟩ := ha true _ (half_pos hε)
  obtain ⟨y,hy'⟩ := ha false _ (half_pos hε)
  refine ⟨x-y,?_⟩
  filter_upwards [hx,hr,hx',hy'] with i hi hi' hh hk
  rw [borel_split hi'.1 hi'.2 hi.1 hi.2.1,map_sub]
  exact (dist_sub_sub_le _ _ _ _).trans ((add_le_add hh hk).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample
