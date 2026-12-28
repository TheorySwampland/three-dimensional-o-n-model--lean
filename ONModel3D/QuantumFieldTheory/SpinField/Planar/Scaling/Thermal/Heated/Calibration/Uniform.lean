module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell

/-! A single interval of small doses works on all sufficiently
late integer meshes at the given nonzero interior point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration

open Critical Filter MeasureTheory NonGaussian
open Dose (OneArm Forest)
open QFTInfra.Foundation (Point)
open Reheat (row)
open Stress (position)
open Equator.Rigid (factor)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    {ε : ℝ} {X : Point 2}

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto T atTop atTop) (ha : OneArm ν) (hf : ∀ᶠ M in atTop, Forest ν T M)
    (hX : X ≠ 0) (hn : ‖X‖ < 1) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ R in atTop, ∀ hR : 0 < R, ∀ t ∈ Set.Icc (0:ℝ) δ,
      let x := Collision.cell (reciprocal R hR) X
      |factor ν S p R hR * (twoPoint ν x - twoPoint (row T t R) x)| ≤ ε := by
  by_contra! h
  let b (i : ℕ) := 1 / (i+1:ℝ)
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc (i : ℕ) : ∃ R ≥ i, ∃ hR : 0 < R, ∃ t ∈ Set.Icc (0:ℝ) (b i),
      let x := Collision.cell (reciprocal R hR) X
      ε < |factor ν S p R hR * (twoPoint ν x - twoPoint (row T t R) x)| := by
    obtain ⟨R,hm,hr⟩ := ((h (b i) (by unfold b; positivity)).and_eventually (eventually_ge_atTop i)).exists
    obtain ⟨hR,t,ht,he⟩ := hm
    exact ⟨R,hr,hR,t,ht,lt_of_not_ge he⟩
  choose u hu hu' s hs he using hc
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  have hw : Tendsto s atTop (𝓝[≥] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun i => (hs i).1) (fun i => (hs i).2) hb,Eventually.of_forall fun i => (hs i).1⟩
  have hl : Vanishing (fun i => reciprocal (u i) (hu' i)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hm := small hν hS hp hT ha hf ht hu' hw hX hn
    (x := fun i => Collision.cell (reciprocal (u i) (hu' i)) X)
    ((Collision.tendsto_rounded X).comp (NonGaussian.Ratio.tendsto_atBot_of_vanishing hl))
  obtain ⟨i,hi⟩ := (hm.abs.eventually_le_const (by rwa [abs_zero] : |(0:ℝ)| < ε)).exists
  exact (he i).not_ge hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration
