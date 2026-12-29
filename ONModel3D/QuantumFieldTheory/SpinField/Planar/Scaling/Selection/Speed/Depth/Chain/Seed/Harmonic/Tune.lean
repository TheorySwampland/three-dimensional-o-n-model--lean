module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Harmonic.Scaled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Harmonic.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Tag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose one finite trigonometric entrance for all sufficiently
well matched field units. The update itself is kept fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction (freeCube)
open StatisticalMechanics Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Layer.Match Recovery.Letter
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open UniqueCFT.Report (Law)
open scoped Topology Classical

variable {I A : Type} [Fintype I] [Fintype A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem loss (T U : Tag.Vector I → Law A) {C η a : ℝ} (hU : Draw.Stable U C)
    (he : ∀ x, Draw.variation (T x) (U x) ≤ η*(1+‖x‖))
    (x : Tag.Vector I) (M : ℝ) (hx : ‖x‖^2 ≤ M) :
    Draw.variation (T x) (U (a • x)) ^ 2 ≤
      4*η^2 + (4*η^2 + 2*C^2*(a-1)^2)*M := by
  have hh := hU.bound x (a • x)
  rw [show a • x - x = (a-1) • x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs] at hh
  have hb := (Draw.variation_triangle (T x) (U x) (U (a • x))).trans (add_le_add (he x) hh)
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hb 2).trans ?_
  let X := η*(1+‖x‖)
  let Y := C*(|a-1| * ‖x‖)
  have h₂ : (X+Y)^2 ≤ 2*X^2 + 2*Y^2 := by nlinarith [sq_nonneg (X-Y)]
  refine h₂.trans ?_
  unfold X Y
  rw [mul_pow,mul_pow,mul_pow,sq_abs]
  have h₃ : (1 + ‖x‖)^2 ≤ 2*(1+M) := by nlinarith [sq_nonneg (1-‖x‖)]
  nlinarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg η),
    mul_le_mul_of_nonneg_left hx (mul_nonneg (sq_nonneg C) (sq_nonneg (a-1)))]

theorem tune (hν : IsFreeBoundaryState betaChi ν) (ψ : RealTest) (f : I → RealTest)
    (e : Tag.Gain) (R : Tag.Vector I → Law A) (freq : ℝ)
    (hR : ∀ a, Continuous fun x => (R x).mass a)
    (hs : ∃ C, Draw.Stable R C) {r₀ : ℝ} (hr : 0 < r₀) :
    ∃ (n : ℕ) (s : ℝ), 0 < n ∧ 0 < s ∧ ∀ᶠ a : ℝ in 𝓝 1, ∀ L : ℕ,
      let U := Harmonic.rule R n s
      square (Tag.ideal ν ψ f R hR e freq L)
        (scaled ν (Tag.tests ψ f) (Tag.channel e U freq)
          (Tag.channel_continuous e U freq (Harmonic.continuous R n s)) a L) ≤ r₀^2 := by
  obtain ⟨M,hM,hF⟩ := Stair.main_bound hν (Tag.menu ψ f)
  obtain ⟨D,hD⟩ := hs
  have hη : ∀ᶠ η : ℝ in 𝓝[>] 0, 4*η^2 + 4*η^2*M < r₀^2 :=
    (show Continuous (fun η : ℝ => 4*η^2 + 4*η^2*M) by fun_prop).continuousWithinAt
      |>.tendsto.eventually_lt_const (by simpa using sq_pos_of_pos hr)
  obtain ⟨η,hη,hη₀⟩ :=
    (hη.and (show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin)).exists
  obtain ⟨n,s,hn,hs,he⟩ := approximate e R freq hD hη₀
  obtain ⟨C₀,hU⟩ := Harmonic.stable R n hs
  let B := Tag.channel_stable e freq hU
  let C := C₀ + 2 * (e.val * |freq|)
  let F := fun a : ℝ => 4*η^2 + (4*η^2 + 2*C^2*(a-1)^2)*M
  have hf : Continuous F := by unfold F; fun_prop
  have hm : F 1 < r₀^2 := by simpa only [F,sub_self,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero] using hη
  refine ⟨n,s,hn,hs,?_⟩
  filter_upwards [hf.continuousAt.tendsto.eventually_le_const hm] with a ha L
  intro U
  let Y := Stair.total ν 0 L (Tag.menu ψ f) (fun _ : Unit => ψ) Prod.snd 0
  let π := freeCube (reference L)
  have hπ : FreeExterior π (StatisticalMechanics.move (Block.center 0 L 0) (box L)) := by
    rw [Block.center,smul_zero,zero_add]
    exact (window_free_exterior L).mono
      (Finset.map_subset_map.mpr (Cut.box_subset (by unfold width; omega)))
  have hi : Integrable (fun σ => Normalize.power (Y σ)) π.toMeasure := by
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    exact Normalize.continuous_power (show Continuous Y from Stair.continuous_readings ..)
  have hb : (∫ σ, Normalize.power (Y σ) ∂π.toMeasure) ≤ M :=
    hF hπ (fun _ : Unit => ψ) Prod.snd
  let J := 4*η^2 + 2*C^2*(a-1)^2
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const (4*η^2)).add (hi.const_mul J)) (.of_forall fun σ => ?_)).trans ?_
  · exact loss _ _ (a := a) B he (Normalize.main (Y σ)) _ (Normalize.main_squared (Y σ))
  rw [integral_add' (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by unfold J; positivity : 0 ≤ J))).trans ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
