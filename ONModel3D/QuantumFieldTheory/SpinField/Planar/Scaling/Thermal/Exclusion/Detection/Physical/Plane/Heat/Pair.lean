module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Exchange

/-! Insert both marked slab readings on the original lattice.
The plane multiplier is left unprojected between their forecasts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat

open Filter MeasureTheory StatisticalMechanics
open Selection.Threshold (Fiber)
open Detection.Positive.Cross (Frame Space)
open Detection.Positive.Transfer (plane)
open Detection.Mixing (borel borel_zero borel_norm)
open Wall (vacuum)
open Wall.Separation.Patch (Reading predictOld)
open Wall.Separation.Patch.Density (behind behind_ae behind_local behind_bounded)
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open scoped Topology InnerProductSpace

variable {ι : Type*} {P : Fiber} {l : Filter ι} {U : Ultrafilter ι}
    {n m p q r : ℕ} {N : ι → ℕ} {C : Frame P l} {X W : Reading}
    {Y Z : ι → Reading} {a b c δ : ℝ}

open Stiffness.Markov (integral_mirror_mul mirror reindex given)
open CenterPlane (measurable_observed)
open Detection.Mixing (bounded_square)
open Detection.Positive.Transfer (law phase)
open Wall.Separation.Patch.Density (predicted)
open Delete.Exterior (radius_limit time_order)
open Stress.Fixed.Construction (prediction_le_integral)
open Thermal.Dose.Transport.Physical.Sample (Strong)

def Inward (F : Reading) :=
  IsBoundedObservable F ∧ DependsOn F (Stiffness.Markov.lower 2 0)

theorem measured (hx : IsBoundedObservable X) :
    ⇑(borel 0 X) =ᵐ[vacuum] given Detection.Positive.Transfer.law (plane 0) X := by
  refine (behind_ae hx 0).trans ?_
  rw [behind_zero]
  exact (predicted hx _).symm

theorem match_pair {F : Reading} (hx : Inward X) (hy : Inward W)
    (hf : TestBound F 1) (hs : DependsOn F (plane 0)) :
    (∫ σ, X (reindex (mirror 2 0) σ) * W σ * F σ ∂vacuum) =
      Boundary.form F (borel 0 X) (borel 0 W) := by
  have hw := hy.1.mul (show IsBoundedObservable F from ⟨hf.1,1,hf.2⟩)
  have hd : DependsOn (fun σ => W σ * F σ) (Stiffness.Markov.lower 2 0) := by
    intro σ τ he
    exact congrArg₂ (· * ·) (hy.2 he) (hs fun x hx => he x (le_of_eq hx))
  have hh := integral_mirror_mul NonGaussian.Threshold.betaChi_pos Detection.Positive.Transfer.phase
    (bounded_square hx.1) (measurable_observed hx.1.1 hx.2).stronglyMeasurable
    (bounded_square hw) (measurable_observed hw.1 hd).stronglyMeasurable
  have hz : given Detection.Positive.Transfer.law (plane 0) (fun σ => W σ * F σ) =ᵐ[vacuum] given Detection.Positive.Transfer.law (plane 0) W * F :=
    condExp_mul_of_stronglyMeasurable_right
      (measurable_observed hf.1 hs).stronglyMeasurable
      (hw.integrable Detection.Positive.Transfer.law) (hy.1.integrable Detection.Positive.Transfer.law)
  refine Eq.trans ?_ (hh.trans ?_)
  · exact integral_congr_ae (.of_forall fun σ => mul_assoc _ _ _)
  refine integral_congr_ae ?_
  filter_upwards [hz,measured hx.1,measured hy.1] with σ hσ h₁ h₂
  change given Detection.Positive.Transfer.law (plane 0) X σ * given Detection.Positive.Transfer.law (plane 0) (fun σ => W σ * F σ) σ = _
  rw [hσ,Pi.mul_apply,h₁,h₂,mul_assoc]

def joined (N : ι → ℕ) (δ : ℝ) (Y Z : ι → Reading) (i : ι) : Reading :=
  fun σ => behind ⌊δ*N i⌋₊ (Y i) σ * Z i σ

theorem Source.inward (h : Source l N Y) (hn : Tendsto N l atTop) (hδ : 0 < δ)
    (hz : Panel l N a b Z) :
    ∀ᶠ i in l, Inward (joined N δ Y Z i) := by
  let c := min (δ/2) 1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨_,_,hx⟩ := h.price c hc (min_le_right _ _)
  have hm := (time_order hn (radius_limit hn hc) (radius_limit hn hδ)
    ((min_le_left _ _).trans_lt (half_lt_self hδ))).1
  filter_upwards [hz,hx,hm] with i hi hh hk
  refine ⟨(behind_bounded hh.1 _).mul ⟨hi.1.1,1,hi.1.2⟩,?_⟩
  intro σ τ he
  refine congrArg₂ (· * ·) (behind_local hh.2.1 ⌊δ*N i⌋₊ fun x hx => he x ?_)
    (hi.2.1 fun x hx => he x ?_)
  · change x 2 ≤ (⌊c*N i⌋₊:ℤ) - ⌊δ*N i⌋₊ at hx
    change x 2 ≤ 0
    omega
  change x 2 ≤ - (⌊a*N i⌋₊:ℤ) at hx
  change x 2 ≤ 0
  omega

theorem Source.one (hn : Tendsto N l atTop) : Source l N (fun _ _ => 1) := by
  refine ⟨.of_forall fun _ _ => zero_le_one,fun r hr _ => ⟨1,one_pos,?_⟩⟩
  have hx : IsBoundedObservable (fun _ => 1) := .of_continuous continuous_const
  filter_upwards [((tendsto_nat_floor_mul_atTop _ hr).comp hn).eventually_gt_atTop 0]
    with i hi
  refine ⟨hx,fun _ _ _ => rfl,(prediction_le_integral hi hx.1 (hx.integrable _)).trans_eq ?_⟩
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat
end
