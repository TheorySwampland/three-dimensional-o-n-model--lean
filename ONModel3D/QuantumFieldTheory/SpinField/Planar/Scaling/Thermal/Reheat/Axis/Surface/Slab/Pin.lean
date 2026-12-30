module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Margin.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Measure
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabPinIntegral

/-! The pinned and unpinned thermal fields agree in mean square in the thin slab limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Collision (grid cell rounded rounded_dist measurable_grid measurable_rounded tendsto_rounded)
open Critical.Drop (axial)
open Length.Return (Active)
open Equator.Rigid.Special.Axis.Margin (pinPoint)
open Equator.Rigid.Special.Axis.Reading (event)
open scoped Topology ContDiff

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    {a z : ℕ → Spacing} {u : ℕ → Length.Band}
open Critical.Rotation (Plane)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTest slabTest_compact slabTime pinTime)

open Equator.Rigid.Special.Axis.Margin (slab_integral_group pinPoint_event_symm continuous_pinTime slab_time_average_tendsto)
open Equator.Rigid.Special.Axis.Trace (sample sample_memLp)

variable {f g ψ : Plane → ℝ}

theorem pin_integral (h : Reheat.Realization S u a z Q) (hS : IsRawField S)
    (hG : Growth η c C) (hη : 0 < η) (hc₀ : 0 < c) (hC : 0 < C)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (b c : Bool) (n m : ℕ) :
    (∫ x : Point 2 × Point 2, Equator.Magnetic.kernel Q 2 ![0,0] ![pinPoint b x.1,pinPoint c x.2] *
      slabTest n hf hfc x.1 * slabTest m hg hgc x.2) =
    ∫ p : ℝ × ℝ, slabTime n p.1 * slabTime m p.2 *
      Transfer.planePair Q f g (pinTime c p.2 - pinTime b p.1) := by
  let K (x y : Point 2) := Equator.Magnetic.kernel Q 2 ![0,0] ![pinPoint b x,pinPoint c y]
  have hQ : Q ∈ family S := ⟨u,a,z,h⟩
  have hl := Reheat.Axis.strict (h.strict hS hG hη hc₀ hC)
  have hi := (sample_pair_limit h hS hG hη hc₀ hC (slabTest_compact n hf hfc)
    (slabTest_compact m hg hgc) b c).1
  obtain ⟨hj,he⟩ := slab_integral_group K hf hfc hg hgc n m 0
    (by simpa only [K, Pi.single_zero, sub_zero] using hi)
  simp only [K, Pi.single_zero, sub_zero, pinPoint_event_symm] at hj he
  rw [he, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hj
  rw [integral_prod _ hj]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  have hi' := Reheat.Axis.planePair_integrable hS hG hη hc₀ hC hQ hl
    hf.continuous hg.continuous hfc hgc (pinTime b p.1) (pinTime c p.2)
  rw [integral_const_mul_of_integrable hi', Reheat.Axis.planePair_translate hS hQ]

theorem pin_limit (h : Reheat.Realization S u a z Q) (hS : IsRawField S)
    (hG : Growth η c C) (hη : 0 < η) (hc₀ : 0 < c) (hC : 0 < C)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (b c : Bool) :
    Tendsto (fun n => ∫ x : Point 2 × Point 2,
      Equator.Magnetic.kernel Q 2 ![0,0] ![pinPoint b x.1,pinPoint c x.2] *
        slabTest n hf hfc x.1 * slabTest n hg hgc x.2) atTop (𝓝 (Transfer.planePair Q f g 0)) := by
  have hQ : Q ∈ family S := ⟨u,a,z,h⟩
  have hl := Reheat.Axis.strict (h.strict hS hG hη hc₀ hC)
  have ht := Reheat.Axis.planePair_continuous hS hG hη hc₀ hC hQ hl
    hf.continuous hg.continuous hfc hgc
  have hh : Continuous (fun p : ℝ × ℝ => pinTime c p.2 - pinTime b p.1) :=
    ((continuous_pinTime c).comp continuous_snd).sub ((continuous_pinTime b).comp continuous_fst)
  have ha := slab_time_average_tendsto (ht.comp hh)
  have hzero (e : Bool) : pinTime e 0 = 0 := by cases e <;> rfl
  simp only [Function.comp_def, Prod.fst_zero, Prod.snd_zero, hzero, sub_zero] at ha
  exact ha.congr fun n => (pin_integral h hS hG hη hc₀ hC hf hfc hg hgc b c n n).symm

theorem pin_cost (h : Reheat.Realization S u a z Q) (hS : IsRawField S)
    (hG : Growth η c C) (hη : 0 < η) (hc₀ : 0 < c) (hC : 0 < C)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      (∫ σ, (sample S (fun _ => z j) (a j) (slabTest n hψ hc) true σ -
        sample S (fun _ => z j) (a j) (slabTest n hψ hc) false σ)^2 ∂(XY.freeState (u j)).toMeasure) < ε := by
  let F n := slabTest n hψ hc
  let K (b c : Bool) (n : ℕ) := ∫ u : Point 2 × Point 2, Equator.Magnetic.kernel Q 2 ![0,0]
    ![pinPoint b u.1,pinPoint c u.2] * F n u.1 * F n u.2
  have he (b c : Bool) : Tendsto (K b c) atTop (𝓝 (Transfer.planePair Q ψ ψ 0)) :=
    pin_limit h hS hG hη hc₀ hC hψ hc hψ hc b c
  have hz := ((he true true).sub ((he true false).const_mul 2)).add (he false false)
  rw [show ∀ x : ℝ, x - 2*x + x = 0 by intro x; ring] at hz
  filter_upwards [hz.eventually_lt_const hε] with n hn
  let X (j : ℕ) := sample S (fun _ => z j) (a j) (F n)
  have hm (b c : Bool) : Tendsto (fun j => ∫ σ, X j b σ * X j c σ ∂(XY.freeState (u j)).toMeasure)
      atTop (𝓝 (K b c n)) := (sample_pair_limit h hS hG hη hc₀ hC
    (slabTest_compact n hψ hc) (slabTest_compact n hψ hc) b c).2
  have hl' := ((hm true true).sub ((hm true false).const_mul 2)).add (hm false false)
  filter_upwards [hl'.eventually_lt_const hn,h.fine.eventually_le_const zero_lt_one] with j hj hj'
  have hx (b : Bool) : MemLp (X j b) 2 (XY.freeState (u j)).toMeasure :=
    sample_memLp (XY.freeState (u j)) hS hj' (fun _ => z j) (F n) b
  exact lt_of_eq_of_lt (by simpa only [sq] using Recovery.Plane.difference (hx true) (hx false)) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab
end
