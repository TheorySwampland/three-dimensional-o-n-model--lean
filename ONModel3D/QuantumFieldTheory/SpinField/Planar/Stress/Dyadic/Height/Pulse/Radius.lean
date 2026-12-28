module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum

/-! # Counting private heights at a fixed block ratio

A panel lies in a ball of bounded radius in height coordinates. In
particular, its price does not grow with the number of spin sites in
the physical block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

variable {I : Type} {N : Nets} {ω : Nets.Sample} {b : Bool} {r L : ℕ}
    {c v : Site} {j : I → Nets.Label} {A : Finset I}

def scaleRadius (m D : ℝ) : ℕ := ⌈252 * m / D⌉₊

theorem scale_bound (N : Nets) (b : Bool) {m : ℝ} (hm : 1 ≤ m) (hD : 0 < N.D) :
    84 * (width ⌊m * N.length b⌋₊ : ℝ) ≤
      N.length b * N.D * (scaleRadius m N.D : ℝ) := by
  have hp : 1 ≤ m * N.length b := one_le_mul_of_one_le_of_one_le hm
    (by linarith [N.length_four b])
  have hh : (width ⌊m * N.length b⌋₊ : ℝ) ≤ 3 * (m * N.length b) := by
    rw [width,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    linarith [Nat.floor_le (show 0 ≤ m * N.length b from zero_le_one.trans hp)]
  have hs : 252 * m ≤ scaleRadius m N.D * N.D :=
    (div_le_iff₀ hD).mp (Nat.le_ceil _)
  have hl := mul_le_mul_of_nonneg_left hs (N.length_pos b).le
  linarith only [hl,hh]

theorem Panel.touched (p : Panel N r ω b j A c L v) {x : Nets.Label}
    (h : touches N r ω c L v x) : Near c L v (N.point ω x) := by
  obtain ⟨_,hx,hu⟩ := h
  exact near_of_meets (p.fits _) hx hu

theorem Panel.height_span (p : Panel N r ω b j A c L v) (hD : 0 < N.D) {x y : Site}
    (hx : touches N r ω c L v (b,x)) (hy : touches N r ω c L v (b,y)) :
    N.length b * N.D * ‖Height.point N.k N.D x - Height.point N.k N.D y‖ ≤
      84 * width L := by
  let z := Height.point N.k N.D x - Height.point N.k N.D y
  have he : ‖N.point ω (b,x) - N.point ω (b,y)‖ ≤ 42 * (width L : ℝ) := by
    have hu := norm_sub_le_norm_sub_add_norm_sub (N.point ω (b,x))
      (Grid.embed (center c L v)) (N.point ω (b,y))
    rw [norm_sub_rev (N.point ω (b,x)) (Grid.embed (center c L v))] at hu
    have h₁ := p.touched hx
    have h₂ := p.touched hy
    unfold Near at h₁ h₂
    linarith only [hu,h₁,h₂]
  have hp := mul_pos (N.length_pos b) hD
  rw [point_delta N ω b x y hD,norm_smul,Real.norm_of_nonneg hp.le] at he
  have hf := mul_le_mul_of_nonneg_left (Grid.le_turn ω.1 z) hp.le
  unfold z at hf
  linarith only [he,hf]

theorem Panel.height_radius (p : Panel N r ω b j A c L v) (hD : 0 < N.D)
    {R : ℕ} (hR : 84 * (width L : ℝ) ≤ N.length b * N.D * (R : ℝ))
    {U : Finset Site} (hu : U.Nonempty)
    (ht : ∀ x ∈ U, touches N r ω c L v (b,x)) :
    ∃ z, ∀ i ∈ U, ‖Height.point N.k N.D i-z‖ ≤ (R : ℝ) := by
  obtain ⟨y,hy⟩ := hu
  refine ⟨Height.point N.k N.D y,fun x hx => ?_⟩
  exact le_of_mul_le_mul_left ((p.height_span hD (ht x hx) (ht y hy)).trans hR)
    (mul_pos (N.length_pos b) hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
