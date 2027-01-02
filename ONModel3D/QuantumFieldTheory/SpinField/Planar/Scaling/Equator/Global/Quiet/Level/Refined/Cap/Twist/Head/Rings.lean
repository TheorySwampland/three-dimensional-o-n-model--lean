module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Chart.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose one exponential majorant before the auxiliary radii are selected. It pays for both orientations of every admissible pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)
open Refined.Blend (Growth)
open scoped Topology ENNReal Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {P Q R X L B : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {p c : ℂ} {s t a b r i o d C ε : ℝ}

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open Refined.Dyadic (step)

variable [TopologicalSpace.SeparableSpace H]

theorem rings (hm : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hs : 0 < s) (c : ℂ) (hb : 0 < b) (ht : 0 < t) {κ : ℝ} :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ᶠ n in atTop, ∀ i o : ℝ, Pair W κ c b (step t n) i o →
      (∃ C : ℝ, 0 ≤ C ∧ 6*C+14 ≤ Z^n ∧
        Chain (W (ball c i)) (W (ball c b)) (W (ball c o)) G.vacuum C) ∧
      (∃ C : ℝ, 0 ≤ C ∧ 6*C+14 ≤ Z^n ∧ Chain (W (ball c o)).commutant
        (W (ball c b)).commutant (W (ball c i)).commutant G.vacuum C) := by
  let l := s*b/2
  let u := 2*(s*b)
  let a := 32*s
  have hl : 0 < l := by unfold l; positivity
  have hu : 0 < u := by unfold u; positivity
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨Z,hZ,h₁⟩ := annulus hm hc hr (s • c) hl u ha ht
  obtain ⟨Z',hZ',h₂⟩ := annulus hm hc hr (s • c) (one_div_pos.mpr hu) (1/l)
    (div_pos ha (sq_pos_of_pos hu)) ht
  have hv := (Dyadic.tends ht).mono_right nhdsWithin_le_nhds
  refine ⟨max Z Z',hZ.trans (le_max_left ..),?_⟩
  filter_upwards [h₁,h₂,hv.eventually_le_const (by positivity : 0 < b/128)]
    with n hn hn' hn₀ i o h
  obtain ⟨C,hC,hc₁,hp⟩ := hn
  obtain ⟨D,hD,hc₂,hq⟩ := hn'
  have hi : l ≤ s*i := by
    unfold l
    linarith only [mul_le_mul_of_nonneg_left
      (by linarith only [h.left.2,hn₀] : b/2 ≤ i) hs.le]
  have ho : s*o ≤ u := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_left
      (by linarith only [h.right.2,hn₀,hb] : o ≤ 2*b) hs.le]
  have hf := mul_le_mul_of_nonneg_left h.cuts.lower.le hs.le
  have hg := mul_le_mul_of_nonneg_left h.cuts.upper.le hs.le
  have hx : s*i + a*step t n ≤ s*b := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_left h.left.1.le hs.le]
  have hy : s*b + a*step t n ≤ s*o := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_left h.right.1.le hs.le]
  rw [Scalar.position hs,Scalar.position hs,Scalar.position hs]
  rw [div_mul_eq_mul_div] at hq
  exact ⟨⟨C,hC,hc₁.trans (pow_le_pow_left₀ (zero_le_one.trans hZ) (le_max_left ..) _),
      forward hp hi ho hf hg hx hy⟩,
    ⟨D,hD,hc₂.trans (pow_le_pow_left₀ (zero_le_one.trans hZ') (le_max_right ..) _),
      reverse hm hc hq hl (mul_nonneg ha.le (Dyadic.pos ht _).le) hi ho hf hg hx hy⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
