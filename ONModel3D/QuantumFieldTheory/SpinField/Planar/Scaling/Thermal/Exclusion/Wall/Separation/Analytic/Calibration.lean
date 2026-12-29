module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.StencilPrice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Residue

/-! The one-point input is a vanishing wall error at each fixed
positive radius. In particular a uniform polynomial price for the
microscopic derivative is a consequence of the shell identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter NonGaussian
open scoped Topology
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (prediction prediction_add_le prediction_nonneg IsBoundedObservable)
open Stress.Fixed.Shell.Slide (bounded_shift)
open Stress.Fixed.Construction.Displacement (central inBox_bounded)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open NonGaussian.Threshold (free_at_chi)
open CenterGap (precise)

variable {ι : Type*} {l : Filter ι} {Z : Experiment ι} {p : ℕ} {Y : ι → Probe}
    {A C q L : ℝ} {f : QFTInfra.Foundation.Point 2 → ℝ}

def Calibrated (Z : Experiment ι) (l : Filter ι) (Y : ι → Probe) : Prop :=
  ∃ L > (0:ℝ), ∀ q : ℝ, 0 < q → q ≤ 1 → ∃ f, Annular q L f ∧
    Tendsto (fun i => prediction
      (precise Z.N Y i - Z.stencil Y (q/2) f i) ⌊q*Z.N i⌋₊) l (𝓝 0)

theorem precise_local (hn : Tendsto Z.N l atTop) (hy : Widths l Z.N p A Y)
    (hq : 0 < q) (hu : q ≤ 1) :
    ∀ᶠ i in l, IsBoundedObservable (precise Z.N Y i) ∧
      DependsOn (precise Z.N Y i) (box ⌊q*Z.N i⌋₊ : Set Site) := by
  have hq' : 0 < q/10000 := by positivity
  filter_upwards [hy _ hq' (by linarith),
    ((tendsto_nat_floor_mul_atTop _ hq').comp hn).eventually_ge_atTop 2] with i hi ha
  have hm := inner_margin hq (show 2 ≤ inner q (Z.N i) from ha)
  have hc := (inBox_bounded _ hi.1 hi.2.1).central free_at_chi 2
  refine ⟨?_,((hc.enlarge (by change inner q (Z.N i)+1 ≤ ⌊q*Z.N i⌋₊; omega)).smul _).dependsOn⟩
  unfold precise central
  exact (((bounded_shift hi.1 _).sub (bounded_shift hi.1 _)).smul _).smul _

theorem Calibrated.priced (h : Z.Calibrated l Y)
    (ht : Current.BoundedTwist) (hZ : 0 < Z.unit)
    (hn : Tendsto Z.N l atTop) (hA : 0 < A) (hC : 0 < C)
    (hy : Widths l Z.N p A Y) (hT : ∀ j, Widths l Z.N 3 C (Z.T j)) :
    Walk.Priced l Z.N (precise Z.N Y) := by
  obtain ⟨L,hL,he⟩ := h
  obtain ⟨B,hB,hb⟩ := stencil_price ht hZ hn hL hA hC hy hT
  refine ⟨p+4,1+B,by positivity,?_⟩
  intro s hs hu
  obtain ⟨g,hg,hm⟩ := he s hs hu
  filter_upwards [hb _ hs hu _ hg,precise_local hn hy hs hu,hm.eventually_le_const zero_lt_one]
    with i hi hj hk
  refine ⟨hj.1,hj.2,?_⟩
  have hp := prediction_add_le (hj.1.sub hi.1) hi.1 ⌊s*Z.N i⌋₊
  rw [sub_add_cancel] at hp
  refine (mul_le_mul_of_nonneg_left hp (pow_nonneg hs.le _)).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_of_le_one_left (prediction_nonneg ..)
    (pow_le_one₀ hs.le hu)).trans hk) hi.2.2

theorem stencil_supported (hn : Tendsto Z.N l atTop) (hy : Widths l Z.N p A Y)
    (hT : ∀ j, Widths l Z.N 3 C (Z.T j)) (hq : 0 < q) (hu : q ≤ 1)
    (g : QFTInfra.Foundation.Point 2 → ℝ) :
    ∀ᶠ i in l, IsBoundedObservable (Z.stencil Y (q/2) g i) ∧
      DependsOn (Z.stencil Y (q/2) g i) (box ⌊q*Z.N i⌋₊ : Set Site) := by
  have hq' : 0 < q/10000 := by positivity
  have hu' : q/10000 ≤ 1 := by linarith
  filter_upwards [((tendsto_nat_floor_mul_atTop _ hq').comp hn).eventually_ge_atTop 2,
    hy _ hq' hu',eventually_all.mpr fun j => hT j _ hq' hu'] with i ha h₁ h₂
  exact ⟨stencil_bounded (fun j => (h₂ j).1) h₁.1 _ _,
    stencil_local Z hq ha h₁.2.1 (fun j => (h₂ j).2.1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
