module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Gain

/-! A distant stress reading controls the sum on the eight reflected
positions through a single pairing with the scalar probe. The original
six-pair lattice observable gives such a probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux

open Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed (IsBoundedObservable IsCylinderProbe IsScalarProbe Observable
  prediction internalAverage internalAverage_dependsOn dependsOn_box_mono)
open Stress.Fixed.Gap (pairing)
open Stress.Fixed.Gap.Infinity
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Classical Topology ContDiff
open Critical
open Stress (Tensor)
open Stress.Fixed (contraction)
open Stress.Fixed.Gap.Visitor (pulse unitShell compact_unitShell)
open Stress.Fixed.Shell.Visitor (physical physical_local)

variable {r L n k : ℕ} {X Y : Observable} {v : Site} {A C R M q : ℝ}
variable {Q : Point 2 → Tensor} {u : Point 2}

def wave (Q : Point 2 → Tensor) (R : ℝ) (u : Point 2) : ℝ :=
  contraction (Q (R • u)) (Stress.strain (pulse 2) u)

def sample (X : Observable) (v : Site) (Δ B : ℝ) (z : Spacing → Spacing)
    (b : Spacing) (w : ℕ+) (u : Point 2) (s : Signs) :=
  Stress.Fixed.Gap.pairing law X (QFTInfra.LatticeMaximalCorrelation.shift (lattice s v)
    (physical Δ B z b w (Stress.strain (pulse 2) (flip s u))))

def ReadsPhysical (Q : Point 2 → Tensor) (R M : ℝ) (u : Point 2) : Prop :=
  ∀ n : ℕ, ∀ ε > (0:ℝ), ∃ (r L : ℕ) (v : Site) (X : Observable) (Δ B : ℝ)
      (z : Spacing → Spacing) (b : Spacing) (w : ℕ+),
    n ≤ r ∧ 2 ≤ L ∧ w.val ≤ L ∧ 10*((L:ℝ)+L) < ‖v‖ ∧ R*r ≤ M*L ∧
    IsBoundedObservable X ∧ DependsOn X (box r : Set Site) ∧ prediction X r ≤ M ∧
    prediction (physical Δ B z b w (Stress.strain (pulse 2) u)) L ≤ M * R^(-(3:ℝ)) ∧
    ∀ s : Signs, |wave Q R (flip s u) - sample X v Δ B z b w u s| ≤ ε

def Reads (Q : Point 2 → Tensor) (R M : ℝ) (u : Point 2) : Prop :=
  ∀ n : ℕ, ∀ ε > (0:ℝ), ∃ (r L : ℕ) (v : Site) (X Y : Observable),
    n ≤ r ∧ 2 ≤ L ∧ 10*((L:ℝ)+L) < ‖v‖ ∧ R*r ≤ M*L ∧
    IsBoundedObservable X ∧ DependsOn X (box r : Set Site) ∧ prediction X r ≤ M ∧
    IsScalarProbe Y ∧ DependsOn Y (box L : Set Site) ∧ prediction Y L ≤ M * R^(-(3:ℝ)) ∧
    |(∑ s : Signs, wave Q R (flip s u)) -
      Stress.Fixed.Gap.pairing law (polar 2 X) (QFTInfra.LatticeMaximalCorrelation.shift v Y)| ≤ ε

theorem ReadsPhysical.toScalar (h : ReadsPhysical Q R M u) : Reads Q R M u := by
  intro n ε hε
  have hs : 0 < (Fintype.card Signs:ℝ) := by positivity
  obtain ⟨r,L,v,X,Δ,B,z,b,w,hr,hL,hw,hv,hb,hX,hx,hx',hy,he⟩ :=
    h n _ (div_pos hε hs)
  refine ⟨r,L,v,X,physical Δ B z b w (Stress.strain (pulse 2) u),hr,hL,hv,hb,hX,hx,hx',
    physical_scalar ..,dependsOn_box_mono hw (physical_local ..),hy,?_⟩
  rw [polar_physical free_at_chi hX,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun s _ => he s).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hs.ne']

theorem move_ratio (hm : 0 < M) (hr : 0 < R) (hL : 2 ≤ L)
    (hk : M*(k:ℝ) ≤ R) (h : R*r ≤ M*L) :
    k*r ≤ L ∧ (r:ℝ)/L ≤ M/R := by
  constructor
  · have he : M*((k:ℝ)*r) ≤ M*L := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)).trans h
    exact_mod_cast le_of_mul_le_mul_left he hm
  rw [div_le_div_iff₀ (by positivity) hr,mul_comm]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
