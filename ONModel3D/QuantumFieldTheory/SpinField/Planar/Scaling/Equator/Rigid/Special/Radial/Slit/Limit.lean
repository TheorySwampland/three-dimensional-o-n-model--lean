module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slit.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slit.Vector

/-! The common ultrafilter matrix elements in both orders.
The future stress acts against the adjoint of the slit applied
to the incoming reading. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Screen

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Stiffness.Markov (reindex lower upper)
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Equator.Loop.Time.Light.Plane (Whole Hilbert nested_le toWhole)
open Equator.Plane.Bridge (Config)
open Selection.Network.Eliminate.Origin.Outside (turn V)
open Selection.Threshold (Fiber)
open Thermal.Exclusion
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Positive.Cross.Plane (State embed)
open Thermal.Exclusion.Detection.Positive.Disk (project0 origin)
open Thermal.Exclusion.Detection.Positive.Disk.Slit (atTime)
open Thermal.Exclusion.Detection.Mixing.Purify (recenter)
open Thermal.Exclusion.Detection.Mixing (borel)
open Thermal.Exclusion.Wall (vacuum)
open Axis.Purity (carry frame Realizes)
open Axis.Purity.Insert (physicalLimit limit_adjoint sandwich)
open Axis.Dilation.Reality (whole)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le U hW) ht

variable {P : Fiber} {j : P.E → Hilbert hν (nested_le U hW) ht} (hj : Axis.Purity.Realizes (Axis.Dilation.Reality.plane hν (nested_le U hW) ht) P j)
    {x y : P.E} {p q a b : ℕ → ℕ} {X Z : ℕ → Observable}
    {Y : ℕ → Wall.Observable} {S : ℕ → Whole ν →L[ℂ] Whole ν}

local notation "C" => Axis.Purity.frame hν hW ht hj

include hj in
private theorem fixed (z : P.E) :
    Axis.Dilation.Reality.limitAct (Axis.Purity.wholes ν) U (J (j z)) = J (j z) := by
  rw [← Axis.Purity.toWhole_real,hj.fixed]

set_option maxHeartbeats 600000 in
theorem lower_limit (hS : Axis.Purity.Insert.Tame U S)
    (hx : Tendsto (fun i => dist (borel (p i) (X i)) ((C).lift i x)) U (𝓝 0))
    (hy : Positive.Disk.Cone.Realizes C (fun i => project0 (Y i)) y)
    (h : ∀ᶠ i in U, IsBoundedObservable (X i) ∧ DependsOn (X i) (lower 2 (p i:ℤ)) ∧
      IsBoundedObservable (Z i) ∧ DependsOn (Z i) (lower 2 (q i:ℤ)) ∧
      DependsOn (Y i) (upper 2 0) ∧ q i = p i + b i + a i ∧
      ∃ (F : Observable) (hF : IsBoundedObservable F) (r : ℕ),
        F = Z i ∘ reindex (turn (p i + b i)) ∧
        DependsOn F {u : Site | |u 0| ≤ (r:ℤ)} ∧ r ≤ a i ∧ r ≤ b i ∧
        S i = sandwich hν hF (a i) (b i)) :
    Tendsto (fun i => ∫ σ, X i σ * atTime (q i) (Y i) σ * Z i σ ∂vacuum)
      U (𝓝 (⟪j y,physicalLimit hν hW ht S (j x)⟫_ℂ).re) := by
  classical
  let v i : Whole ν := if hi : IsBoundedObservable (X i) then V ν (p i) (X i) hi else 0
  have hv : ∀ᶠ i in U, (whole ν).act (v i) = v i := by
    filter_upwards [h] with i hi
    rw [show v i = _ from dite_eq_left hi.1]
    exact real_row hi.1 (p i)
  have hc : Tendsto (fun i => dist (carry hν (v i)) ((C).lift i x)) U (𝓝 0) := by
    refine hx.congr' ?_
    filter_upwards [h] with i hi
    rw [show v i = _ from dite_eq_left hi.1,carry_eq]
  have hp : ∀ᶠ i in U,
      (∫ σ, X i σ * atTime (q i) (Y i) σ * Z i σ ∂vacuum) =
        ⟪embed (project0 (Y i)),carry hν (S i (v i))⟫_ℝ ∧
      ∀ w : Whole ν, ⟪carry hν w,carry hν (S i (v i))⟫_ℝ = (⟪w,S i (v i)⟫_ℂ).re := by
    filter_upwards [h] with i hi
    obtain ⟨hX,hd,hZ,hz,hy',he,F,hF,r,hf,hb,h₁,h₂,hs⟩ := hi
    rw [hs,show v i = _ from dite_eq_left hX]
    exact lower_pair hν hX hZ hF hd hz hf hb h₁ h₂ he hy'
  exact (bridge hν hW ht hS (fixed hν hW ht hj x) hv hc hy (hp.mono fun _ hi => hi.2)).congr'
    (hp.mono fun _ hi => hi.1.symm)

set_option maxHeartbeats 600000 in
theorem upper_limit (hS : Axis.Purity.Insert.Tame U S)
    (ho : Positive.Disk.Cone.Realizes C (fun _ => origin) y)
    {B : ℕ → State →L[ℝ] State}
    (hx : Positive.Disk.Cone.Realizes C (fun i => (B i).adjoint (state (p i) (X i))) x)
    (Z : ℕ → Wall.Observable)
    (h : ∀ᶠ i in U, IsBoundedObservable (X i) ∧ DependsOn (X i) (lower 2 (p i:ℤ)) ∧
      DependsOn (Y i) (upper 2 0) ∧ DependsOn (recenter (p i) (Z i)) (upper 2 1) ∧
      project0 (Y i * recenter (p i) (Z i)) = B i (project0 (recenter (p i) (Z i))) ∧
      ∃ (F : Observable) (hF : IsBoundedObservable F) (r : ℕ),
        F = ⇑(Z i) ∘ reindex (turn (p i + b i)) ∧
        DependsOn F {u : Site | |u 0| ≤ (r:ℤ)} ∧ r ≤ a i ∧ r ≤ b i ∧
        S i = sandwich hν hF (a i) (b i)) :
    Tendsto (fun i => ∫ σ, X i σ * atTime (p i) (Y i) σ * Z i σ ∂vacuum)
      U (𝓝 (⟪j y,physicalLimit hν hW ht S (j x)⟫_ℂ).re) := by
  let v := V ν 0 1 one_bounded
  have hc : Tendsto (fun i => dist (carry hν v) ((C).lift i y)) U (𝓝 0) := by
    have he : carry hν v = embed origin :=
      (carry_eq hν one_bounded 0).trans (project0_borel 1).symm
    rw [he]
    exact ho
  have hS' : Axis.Purity.Insert.Tame U (fun i => (S i).adjoint) := by
    obtain ⟨c,hc⟩ := hS
    exact ⟨c,hc.mono fun i hi => by rwa [LinearIsometryEquiv.norm_map]⟩
  have hp : ∀ᶠ i in U,
      (∫ σ, X i σ * atTime (p i) (Y i) σ * Z i σ ∂vacuum) =
        ⟪embed ((B i).adjoint (state (p i) (X i))),carry hν ((S i).adjoint v)⟫_ℝ ∧
      ∀ w : Whole ν, ⟪carry hν w,carry hν ((S i).adjoint v)⟫_ℝ = (⟪w,(S i).adjoint v⟫_ℂ).re := by
    filter_upwards [h] with i hi
    obtain ⟨hX,hd,hy',hz,hB,F,hF,r,hf,hb,h₁,h₂,hs⟩ := hi
    rw [hs]
    exact upper_pair hν hX (Z i) hF hd hf hb h₁ h₂ hy' hz hB
  have hf := bridge hν hW ht hS' (fixed hν hW ht hj y) (v := fun _ => v)
    (.of_forall fun _ => real_row one_bounded 0) hc hx (hp.mono fun _ hi => hi.2)
  rw [limit_adjoint hν hW ht hS,ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (𝕜 := ℂ) (physicalLimit hν hW ht S (j x)) (j y),Complex.conj_re] at hf
  exact hf.congr' (hp.mono fun _ hi => hi.1.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Screen
end
