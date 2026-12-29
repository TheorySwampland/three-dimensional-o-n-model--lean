module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Uniform.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Tail
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Product
import Mathlib.Tactic.Ring

/-! Normalize each test separately to retain the product of the input
seminorms in the actual posterior estimate. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation (covariance)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Local.Control (size_smul)
open LocalTest (regular times times_comm)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A}
    {hk : K.push q = q} {e : Estimates hk}
    {ι : Type*} [DecidableEq ι] {h : Row ι hk}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

private theorem times_smul_right (c : ℝ) (f g : regular hk) :
    times f (c • g) = c • times f g := by
  rw [times_comm f, times_smul_left, times_comm g]

private theorem covariance_scale_left (c : ℝ) (f g : regular hk) (d : ι →₀ ℕ) :
    covariance T (c • f) g d = c • covariance T f g d := by
  simp only [covariance, times_smul_left, map_smul, smul_sub, convolve, Finset.smul_sum]

private theorem covariance_scale_right (c : ℝ) (f g : regular hk) (d : ι →₀ ℕ) :
    covariance T f (c • g) d = c • covariance T f g d := by
  simp only [covariance, times_smul_right, map_smul, smul_sub, convolve, Finset.smul_sum]

private theorem continuous_cost_product {I : Type*} (J : List I) (c : I → ℝ) :
    Continuous (fun δ : ℝ => (J.map fun i => c i + δ).prod) := by
  induction J with
  | nil => exact continuous_const
  | cons i J ih => exact (continuous_const.add continuous_id).mul ih

private theorem grouped_scale (hh : Homogeneous q) {I : Type*} (J : List I)
    (g : I → regular hk) (x : I → Site) (a : I → ℝ) :
    grouped e hh J (fun i => a i • g i) x = (J.map a).prod • grouped e hh J g x := by
  induction J with
  | nil => simp [grouped]
  | cons i J ih =>
    change times (shiftMap hk hh (x i) (a i • g i))
      (grouped e hh J (fun j => a j • g j) x) =
        (a i * (J.map a).prod) • times (shiftMap hk hh (x i) (g i)) (grouped e hh J g x)
    rw [map_smul, ih, times_smul_left, times_smul_right, smul_smul]

set_option maxHeartbeats 700000 in
theorem actual_far_controlled (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (hT : LocalTest.Approaches (finiteWeights e h h₀) cubes.box T)
    (K₀ : ℕ) {I : Type*} (J : List I) (d : ι →₀ ℕ)
    (m p w : ℕ) (hp : 2 ≤ p) :
    ∃ k s : ℕ, 2 ≤ s ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ (f : regular hk) (g : I → regular hk) (x : I → Site),
      (∀ i ∈ J, ∀ j ∈ J, ‖x i‖ ≤ (K₀:ℝ)*‖x j‖) →
      (∀ i ∈ J, (threshold r K₀ d.degree n : ℝ) < ‖x i‖) →
      Moment.size hk m p (covariance T f (grouped e hh J g x) d).val ≤
        (Orbit.weight w n)⁻¹ * Moment.size hk k s f.val *
          (J.map fun i => Moment.size hk k s (g i).val).prod := by
  obtain ⟨k,s,hs,N,hN⟩ := actual_far_unit he hh h₀ hT K₀ J d m p w hp
  refine ⟨k,s,hs,N,?_⟩
  intro n hn f g x hx hfar
  let cost (y : regular hk) := Moment.size hk k s y.val
  let W := (Orbit.weight w n)⁻¹
  let F (δ : ℝ) := (cost f + δ)⁻¹ • f
  let G (δ : ℝ) (i : I) := (cost (g i) + δ)⁻¹ • g i
  have hpos (δ : ℝ) (hδ : 0 < δ) (y : regular hk) : 0 < cost y + δ :=
    add_pos_of_nonneg_of_pos (Moment.size_nonneg ..) hδ
  have hnormalize (δ : ℝ) (hδ : 0 < δ) (y : regular hk) :
      cost ((cost y + δ)⁻¹ • y) ≤ 1 := by
    change Moment.size hk k s (((cost y + δ)⁻¹ • y : regular hk).val) ≤ 1
    rw [size_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos δ hδ y).le),
      ← div_eq_inv_mul, div_le_one (hpos δ hδ y)]
    exact le_add_of_nonneg_right hδ.le
  have hbound (δ : ℝ) (hδ : 0 < δ) :
      Moment.size hk m p (covariance T f (grouped e hh J g x) d).val ≤
        W * (cost f + δ) * (J.map fun i => cost (g i) + δ).prod := by
    have hF : f = (cost f + δ) • F δ :=
      (smul_inv_smul₀ (hpos δ hδ f).ne' f).symm
    have hG : g = fun i => (cost (g i) + δ) • G δ i :=
      funext fun i => (smul_inv_smul₀ (hpos δ hδ (g i)).ne' (g i)).symm
    have hprod : 0 ≤ (J.map fun i => cost (g i) + δ).prod := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact (hpos δ hδ (g i)).le
    have h := hN n hn (F δ) (G δ) (hnormalize δ hδ f)
      (fun i _ => hnormalize δ hδ (g i)) x hx hfar
    conv_lhs => rw [hF, hG]
    rw [grouped_scale, covariance_scale_left, covariance_scale_right, size_smul, size_smul,
      Real.norm_of_nonneg (hpos δ hδ f).le, Real.norm_of_nonneg hprod]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hprod)
      (hpos δ hδ f).le).trans_eq (by ring)
  have hcont := continuous_cost_product J (fun i => cost (g i))
  have hc : Continuous (fun δ : ℝ => W * (cost f + δ) *
      (J.map fun i => cost (g i) + δ).prod) :=
    (continuous_const.mul (continuous_const.add continuous_id)).mul hcont
  have hlim : Tendsto (fun δ : ℝ => W * (cost f + δ) * (J.map fun i => cost (g i) + δ).prod)
      (𝓝[>] (0:ℝ)) (𝓝 (W * (cost f + 0) * (J.map fun i => cost (g i) + 0).prod)) :=
    hc.continuousWithinAt
  have hevent : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  simpa only [add_zero, W, cost] using ge_of_tendsto hlim (hevent.mono hbound)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
