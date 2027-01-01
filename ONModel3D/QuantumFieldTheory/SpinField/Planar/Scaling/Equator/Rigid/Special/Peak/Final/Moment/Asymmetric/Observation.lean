module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A mark is tested at a short wall for the interaction with the core
and at a long wall for the subtracted vacuum term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

def B₀ (F : Frame) (d : ℝ) := Count.inner (exp F.t) (d/8)
def B₁ (F : Frame) (d : ℝ) := Center.screen F (unitSize d)

def Joint (F : Frame) (d : ℝ) (g : Point 2 → ℝ) (H : ℝ) :=
  ∀ X : Observable, IsBoundedObservable X → DependsOn X (box (B₀ F d) : Set Site) →
    DependsOn (X*reduced F.ν (F.weight g)) (box (B₁ F d) : Set Site) ∧
      prediction (X*reduced F.ν (F.weight g)) (B₁ F d) ≤ H * prediction X (B₀ F d) * F.mass g

structure Observation (F : Frame) (d : ℝ) (X : Observable) (V : ℝ) : Prop where
  scalar : IsScalarProbe X
  localSupport : DependsOn X (box (B₀ F d) : Set Site)
  support : DependsOn X (box (B₁ F d) : Set Site)
  localPrice : prediction X (B₀ F d) ≤ V
  price : prediction X (B₁ F d) ≤ V

theorem prediction_unit (hn : 0 < n) : prediction 1 n ≤ 1 := by
  have hb : IsBoundedObservable 1 := .of_continuous continuous_const
  exact (Construction.prediction_le_integral hn hb.1 (hb.integrable _)).trans (by simp)

theorem unit_observation (ht : 10^6 ≤ exp F.t) (hd : 10^10 ≤ d)
    (hρ : F.ρ ∈ Ioc (0:ℝ) (1/10^10)) : Observation F d 1 1 := by
  have he : Center.Window F (unitSize d) := ⟨ht,by unfold unitSize; linarith only [hd],hρ⟩
  have hh := mul_le_mul hd ht (by norm_num) (by linarith only [hd])
  refine ⟨⟨.of_continuous continuous_const,⟨0,fun _ _ _ => rfl⟩,fun _ _ _ _ => rfl⟩,
    fun _ _ _ => rfl,fun _ _ _ => rfl,prediction_unit ?_,prediction_unit ?_⟩
  · exact (Count.inner_bounds (by linarith only [hh] : 128 ≤ d/8*exp F.t)).1
  exact lt_of_lt_of_le (by norm_num) he.positive

theorem Observation.joint (h : Observation F d X V) (hj : Joint F d g H)
    (hh : 0 ≤ H) (hm : 0 ≤ F.mass g) (he : F.mass g ≤ J) :
    DependsOn (X*reduced F.ν (F.weight g)) (box (B₁ F d) : Set Site) ∧
      prediction (X*reduced F.ν (F.weight g)) (B₁ F d) ≤ V*H*J := by
  obtain ⟨hs,hp⟩ := hj X h.scalar.bounded h.localSupport
  refine ⟨hs,hp.trans ?_⟩
  have hv := (prediction_nonneg ..).trans h.localPrice
  rw [mul_comm V]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h.localPrice hh) he hm (mul_nonneg hh hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
