module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Exterior.CenterMark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Blank.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Mirror
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate the inner special flux in the actual tilted law, using the empty
center to evaluate its prediction at the wall of the center insertion. -/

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

open Rigid.Special.Source.Flux (field)
open Rigid.Special.WallFilter (prediction_le_m)

structure PolarPrice (κ : Primitive.Control) (K : ℝ) : Prop where
  positive : 0 < K
  bound : ∀ {F : Frame} {U : Raw} {b u L M T : ℝ}
      {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)},
    Stage κ F U F.A b (u/64) L M Y O T → ∀ i : Fin 3,
      prediction (Rigid.Special.Source.Flux.marked F U b F.A i) (core F u) ≤
        K*L*M*b^(4*κ.δ)*(u/64)^(-(2+4*κ.δ))

theorem polar_price (κ : Primitive.Control) : ∃ K, PolarPrice κ K := by
  obtain ⟨K,hK,h⟩ := Rigid.Special.Source.Flux.transfer κ
  refine ⟨K,hK,?_⟩
  intro F U b u L M T Y O hs i
  have hp := h hs.free hs.positive hs.room hs.cubic hs.scalar hs.entries
    hs.mark hs.bounded hs.support hs.cost hs.access hs.start hs.range hs.visit
  exact (prediction_le_m _ _ i).trans hp

theorem inner_price (hr : F.Ready P u) (hf : PositiveSource f B)
    (hb : IsBoundedObservable (Y*X)) (hs : DependsOn (Y*X) (box (core F u) : Set Site))
    (he : prediction (Y*X) (core F u) ≤ K) :
    |read F f (F.mask u 0 f X) Y| ≤ P.A*K := by
  have hp := hr.paid_terminal le_rfl hr.small hf hb hs 0
  rw [shift_zero] at hp
  have hw := Frame.paid_mean P.free hr.smooth hf.toCompactSource hf.nonneg hp
  rw [read,Frame.mask,← mul_assoc]
  exact hw.trans (mul_le_mul_of_nonneg_left he P.wall.pos.le)

theorem scalar_inner (hr : F.Ready P q) (hf : PositiveSource f B)
    (h : PolarPrice κ K) (hs : Stage κ F U F.A b (q/64) L M W O T) (i : Fin 3) :
    |read F f (F.mask q 0 f F.A) (Rigid.Special.Source.Flux.field F U b i)| ≤
      P.A*(K*L*M*b^(4*κ.δ)*(q/64)^(-(2+4*κ.δ))) :=
  inner_price hr hf (hs.read i).bounded (hs.read i).support (h.bound hs i)

theorem magnetic_inner (hr : F.Ready P q) (hf : PositiveSource f B)
    (h : Laws F b U L c) (hq : 4096*b ≤ q) (i : Fin 3) :
    |read F f (F.mask q 0 f (F.point 0)) (Rigid.Special.Source.Flux.field F U b i)| ≤ P.A*(c.second L*c.B*b^(1/4:ℝ)) := by
  have hx : ‖(0:Point 2)‖ ≤ F.ρ := by rw [norm_zero]; exact hr.smooth.le
  have hn : 4096*core F b ≤ core F q := by
    refine Nat.le_floor ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have hm := (Count.inner_bounds h.place.fine).2.1
    unfold core
    linarith only [hm,mul_le_mul_of_nonneg_right hq (exp_pos F.t).le]
  have hl := h.special_local hx i
  exact inner_price hr hf hl.1 (dependsOn_box_mono hn hl.2) (h.special_price hx hn i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
