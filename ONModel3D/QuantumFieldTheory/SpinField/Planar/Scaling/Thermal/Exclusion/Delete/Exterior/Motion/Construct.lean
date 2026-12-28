module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Threshold

/-! Combine genuine two-plane measurements, the local purity test and
finite-band stress paths. No spacing or energy cutoff occurs in the
resulting first-plane constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Mixing (borel Priced Tested)
open Detection.Positive.Cross (Frame)
open Stress.Fixed.Gap.Compact (ProductControl)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {ν : Measure E}
    {ι : Type*} {l : Filter ι} {P : Fiber} [CompleteSpace P.E]
    {r p : ι → ℕ} {C : Frame P l} {T : P.E →L[ℝ] P.E}
    {η : Type*} [Fintype η] {c δ M L : ℝ}
open Selection.Threshold (band)
open Detection.Mixing (RegularHeat)
variable {S : Motion P} {t : ℝ}
open Detection.Mixing (distance factor factor_mono factor_pos Local PositivePlane)
open Detection.Positive.Cross (stepped previous)
open Module

variable {N : ι → ℕ}

def Shell (η : Type*) [Fintype η] (ν : Measure E) (C : Frame P l)
    (S : Motion P) (N : ι → ℕ) (c M L : ℝ) (J : ℕ) : Prop :=
  ∀ s > (0:ℝ), ∀ r : ι → ℕ, Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 s) →
    Paths η ν C S r (fun i => distance (r i) J) (factor J*s) c (L/factor J) M

theorem construct [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] [IsFiniteMeasure ν]
    (ht : Current.BoundedTwist) (hn : Tendsto N l atTop) (hh : RegularHeat P)
    (hp : PositivePlane C) (hu : S.UnitStep) (ha : Plates C S N)
    (hd : finrank ℝ E = 3) (hν : ν ≤ μ) (hc : 0 < c) (hc' : c ≤ 1)
    (hm : 0 ≤ M) (hL : 0 ≤ L) (hs : ∀ᶠ J in atTop, Shell η ν C S N c M L J)
    (hl : ∀ᶠ J in atTop, ∀ s > (0:ℝ), ∀ r : ι → ℕ,
      Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 s) → Local C r (fun i => distance (r i) J)) :
    ∃ A > (0:ℝ), ∀ᶠ J in atTop, System C S N J A := by
  obtain ⟨A,hA,h⟩ := threshold η C ht hd hν hc hc' hm hL
  refine ⟨A,hA,?_⟩
  filter_upwards [h,hs,hl] with J hj hv hg
  refine ⟨hj.1,hA,hp,fun x _ hx => ha.step hn hh hu x hx,ha.double hn,?_,hg⟩
  intro s h₀ r hr p hq
  have h₉ : 9*s < factor J*s := mul_lt_mul_of_pos_right
    (lt_of_lt_of_le (by norm_num [factor] : 9 < factor 3) (factor_mono hj.1)) h₀
  have h₂ : ∀ᶠ i in l, 2 ≤ r i := by
    filter_upwards [stepped h₀ (previous hn h₀ hr)] with i hi
    omega
  have h₈ : ∀ᶠ i in l, 8*r i < distance (r i) J := by
    filter_upwards [h₂] with i hi
    have h' := Nat.mul_le_mul_right (2*r i) (Nat.pow_le_pow_right
      (by decide : 0 < 2) hj.1)
    unfold distance
    omega
  have hx := hj.2 ((hv _ h₀ _ hr).moves ht hh (mul_pos (factor_pos _) h₀) h₂ h₈)
  exact change_plane hx ht hn h₀ h₉ hr (plate_limit hr J) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
