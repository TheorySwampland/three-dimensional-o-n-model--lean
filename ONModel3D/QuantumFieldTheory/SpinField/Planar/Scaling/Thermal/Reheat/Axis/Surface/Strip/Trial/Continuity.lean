module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Assembly.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Word.Period
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Null

/-! Digit insertions are almost everywhere continuous and survive canonical angular sampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light.Slab
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open Planar.Recovery.Plane.Sheet.Mirror (Gate gate reflection)
open Planar.Recovery.Plane.Sheet.Mirror.Time (translate Bounded)
open Word (Regular Period limits)
open Surface.Plane (Whole unitVector step)
open scoped Topology ComplexInnerProductSpace Matrix.Norms.L2Operator

open Set Real
open Equator.Plane (coordinate digit word)
open Equator.Plane.Bridge (hit hit_iff)
open Equator.Loop.Time.Light.Slab.Torus (digit_locally_constant continuous_reflection sample_tendsto sample_hit_eventually)
open CenterPlane

variable (β : Length.Band)

theorem ae_off_grid :
    ∀ᵐ σ ∂(XY.freeState β).toMeasure, ∀ (x : Site) (k n : ℕ), (2:ℝ)^(k+1)*coordinate (σ x) ≠ n := by
  simp only [ae_all_iff]
  intro x k n
  let c : ℝ := 2^(k+1)
  let q := Circle.exp (π-2*π*((n:ℝ)/c))
  filter_upwards [XY.ae_square_ne (XY.freeState_gibbs β) x (fun _ => q^2) continuous_const (by intros; rfl)]
    with σ hσ
  intro h
  have hc : 0 < c := by unfold c; positivity
  have hq : coordinate (σ x) = (n:ℝ)/c := (eq_div_iff hc.ne').mpr (mul_comm _ c ▸ h)
  apply hσ
  exact congrArg (fun a : Circle => a^2) (by rw [← Equator.Plane.Angle.recover (σ x),hq])

theorem ae_digit_locally_constant :
    ∀ᵐ σ ∂(XY.freeState β).toMeasure, ∀ (x : Site) (k : ℕ), ∀ᶠ τ in 𝓝 σ, digit k (τ x) = digit k (σ x) := by
  filter_upwards [ae_off_grid β] with σ hs
  intro x k
  exact (continuous_apply x).continuousAt.eventually (digit_locally_constant k (σ x) (hs x k))

theorem ae_hit_locally_constant {s : Finset Bit} (a : Row s) :
    ∀ᵐ σ ∂(XY.freeState β).toMeasure, ∀ᶠ τ in 𝓝 σ, (τ ∈ hit a ↔ σ ∈ hit a) := by
  filter_upwards [ae_digit_locally_constant β] with σ hσ
  have hw : ∀ᶠ τ in 𝓝 σ, ∀ i : ↥s, word τ i = word σ i :=
    eventually_all.mpr fun i => hσ _ _
  filter_upwards [hw] with τ hτ
  rw [hit_iff,hit_iff]
  exact forall_congr' fun i => by rw [hτ i]

theorem ae_continuousAt_hit {s : Finset Bit} (a : Row s) {Y : Type*} [Zero Y] [TopologicalSpace Y]
    {F : Config → Y} (hF : ∀ᵐ σ ∂(XY.freeState β).toMeasure, ContinuousAt F σ) :
    ∀ᵐ σ ∂(XY.freeState β).toMeasure, ContinuousAt ((hit a).indicator F) σ := by
  filter_upwards [ae_hit_locally_constant β a,hF] with σ hs hc
  by_cases h : σ ∈ hit a
  · exact hc.congr (hs.mono fun τ hτ => (indicator_of_mem (hτ.mpr h) _).symm)
  · exact continuousAt_const.congr (hs.mono fun τ hτ => (indicator_of_notMem (mt hτ.mp h) _).symm)

theorem gate_continuousAt {s : Finset Bit} {x y : Row s} (B : Gate x y) :
    ∀ᵐ σ ∂(XY.freeState β).toMeasure, ContinuousAt (Surface.Plane.Speed.Mirror.Block.value β B) σ :=
  ae_continuousAt_hit β x (.of_forall fun _ =>
    (Complex.continuous_ofReal.comp ((Surface.Plane.Speed.Mirror.Block.continuous_factor β B).comp (continuous_reflection 0 0))).continuousAt)

theorem ae_continuousAt_shift {Y : Type*} [TopologicalSpace Y] (a : Site) {F : Config → Y}
    (hF : ∀ᵐ σ ∂(XY.freeState β).toMeasure, ContinuousAt F σ) :
    ∀ᵐ σ ∂(XY.freeState β).toMeasure, ContinuousAt (F ∘ shift a) σ := by
  have hp := Surface.Plane.shift_preserves β a
  filter_upwards [hp.quasiMeasurePreserving.ae hF] with σ hs
  exact hs.comp (continuous_shift a).continuousAt

theorem ae_continuousAt_translate (t : ℤ) {F : Config → ℂ}
    (hF : ∀ᵐ σ ∂(XY.freeState β).toMeasure, ContinuousAt F σ) :
    ∀ᵐ σ ∂(XY.freeState β).toMeasure, ContinuousAt (Recovery.Plane.Sheet.Mirror.Time.translate t F) σ :=
  ae_continuousAt_shift β _ hF

local notation "timeShift" => Planar.Recovery.Plane.Sheet.Mirror.Time.translate

variable {T : Type} [AddCommGroup T]
  (F : ∀ n, Angular.Bits n → Spin 2) (p : Site →+ T)

theorem sample_gate_tendsto (hF : ∀ n u, Angular.read n (F n u) = u)
    (ht : ∀ x, Tendsto (fun n => F n (Angular.read n x)) atTop (𝓝 x))
    {s : Finset Bit} {x y : Row s} (B : Gate x y) (t : ℤ) (η : PeriodicConfig 2 T) :
    Tendsto (fun n => timeShift t (Surface.Plane.Speed.Mirror.Block.value β B) (Torus.sample F p n η)) atTop
      (𝓝 (timeShift t (Surface.Plane.Speed.Mirror.Block.value β B) (extendPeriod p η))) := by
  let a : Site := Pi.single 0 t
  let G : SpinConfiguration 2 → ℂ := fun σ => Surface.Plane.Speed.Mirror.Block.factor β B (reflection 0 0 σ)
  have hG : Continuous G := Complex.continuous_ofReal.comp
    ((Surface.Plane.Speed.Mirror.Block.continuous_factor β B).comp (continuous_reflection 0 0))
  have h := ((hG.comp (continuous_shift a)).tendsto _).comp (sample_tendsto F p ht η)
  have he := sample_hit_eventually F p hF x a η
  change Tendsto (fun n => (hit x).indicator G (shift a (Torus.sample F p n η))) atTop
    (𝓝 ((hit x).indicator G (shift a (extendPeriod p η))))
  by_cases hx : shift a (extendPeriod p η) ∈ hit x
  · rw [indicator_of_mem hx]
    exact h.congr' (he.mono fun _ hn => (indicator_of_mem (hn.mpr hx) _).symm)
  · rw [indicator_of_notMem hx]
    exact tendsto_const_nhds.congr' (he.mono fun _ hn => (indicator_of_notMem (mt hn.mp hx) _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial
end
