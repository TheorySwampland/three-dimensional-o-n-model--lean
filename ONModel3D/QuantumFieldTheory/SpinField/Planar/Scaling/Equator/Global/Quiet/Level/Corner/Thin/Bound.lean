module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Vacuum charge of two separated thin layers over a line. The estimate
is uniform in the outer windows. The inner openings are two fixed disjoint
piecewise affine roofs multiplied by the thickness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open Set
open Arm.Slot.Step.Jump
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open PulseWord.Algebra
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped ENNReal ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {a w W h r c : ℝ} {A B : Set ℂ}

open Loop.Time Filter
open UniqueCFT.Entropy.Notch (opening opening_open)
open scoped Topology

variable {t : ℕ → ℝ} {V : Filter Light.Index} {f g : Profile} {b x y ε : ℝ}

/-- The band of height d about an interval with centre x and radius a. -/
def InBand (x a d : ℝ) (A : Set ℂ) : Prop :=
  ∀ z ∈ A, |z.re-x| < a ∧ |z.im| < d

theorem InBand.bounded (hA : InBand x a h A) : Bornology.IsBounded A := by
  refine isBounded_iff_forall_norm_le.mpr ⟨a+|x|+h,fun z hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := hA _ hz
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add
    (by linarith only [abs_sub_abs_le_abs_sub z.re x,h₁]) h₂.le)

private theorem gap (hxy : a+b < |x-y|) (hz : |w-y| < b) :
    a < |x-y|-b ∧ |x-y|-b < |w-x| := by
  have hh := abs_sub_le x w y
  rw [abs_sub_comm x w] at hh
  constructor <;> linarith only [hh,hxy,hz]

private theorem in_opening (hh : 0 < h) (hf : ∀ u, 0 < f u → |u-x| < a)
    (hc : ∀ u, f u ≤ c) : InBand x a (c*h) (opening (h • f)) := by
  intro z hz
  have hp : 0 < z.im := hz.1
  have ht : z.im < h * f z.re := hz.2
  refine ⟨hf _ (pos_of_mul_pos_right (hp.trans ht) hh.le),?_⟩
  rw [abs_of_pos hp,mul_comm]
  exact ht.trans_le (mul_le_mul_of_nonneg_left (hc _) hh.le)

theorem separated_sides [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V)
    (p : Boxes G) (ha : 0 < a) (hxy : a+b < |x-y|) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ A B, IsOpen A → IsOpen B →
      InBand x a (c*h) A → InBand y b (c*h) B → Sides G A B (ENNReal.ofReal (ε*h)) := by
  have hs : a < |x-y|-b := by linarith only [hxy]
  filter_upwards [sides q p ha hs hc hε] with h hh
  intro A B ho hu hA hB
  exact hh x A B ho hu hA fun z hz => ⟨(gap hxy (hB z hz).1).2,(hB z hz).2⟩

theorem pair_small [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V)
    (p : Boxes G) (u : RoofDual G)
    (ha : 0 < a) (hb : 0 < b) (hxy : a+b < |x-y|) (hc : 0 < c)
    (hf : Roof f) (hg : Roof g) (h₀ : 0 < g y)
    (hf₁ : ∀ v, 0 < f v → |v-x| < a) (hg₁ : ∀ v, 0 < g v → |v-y| < b)
    (hf₂ : ∀ v, f v ≤ c) (hg₂ : ∀ v, g v ≤ c) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ A B, IsOpen A → IsOpen B →
      InBand x a (c*h) A → InBand y b (c*h) B →
      (∀ z ∈ A, z.im < 0) → (∀ z ∈ B, z.im < 0) →
      pair G (h • f) (h • g) A B ≤ ENNReal.ofReal (ε*h) := by
  have he : 0 < ε/4 := by positivity
  have hyx : b+a < |y-x| := by rwa [add_comm,abs_sub_comm]
  filter_upwards [separated_sides q p ha hxy hc he,separated_sides q p hb hyx hc he,
    removed_pair u hf hg,self_mem_nhdsWithin] with h hi hj hu hh
  have hh' : 0 < h := hh
  intro A B ho hv hA hB hs ht
  have hX := in_opening hh' hf₁ hf₂
  have hY := in_opening hh' hg₁ hg₂
  have hfo := opening_open (roof_scale hf hh')
  have hgo := opening_open (roof_scale hg hh')
  have hn : (opening (h • g)).Nonempty :=
    ⟨⟨y,h*g y/2⟩,half_pos (mul_pos hh' h₀),half_lt_self (mul_pos hh' h₀)⟩
  have hd (v : ℝ) (hu : 0 < (h • f) v) (hv : 0 < (h • g) v) : False := by
    have h₁ := hf₁ v (pos_of_mul_pos_right hu hh'.le)
    have h₂ := hg₁ v (pos_of_mul_pos_right hv hh'.le)
    exact h₁.not_ge ((gap hxy h₂).1.trans (gap hxy h₂).2).le
  refine (pair_le q (roof_scale hf hh') (roof_scale hg hh') hd hn hu.1 hu.2.1 hu.2.2
    ho hv hA.bounded hB.bounded hs ht
    (hi _ _ hfo hgo hX hY) (hi _ _ hfo hv hX hB)
    (hj _ _ hgo ho hY hA) (hi _ _ ho hv hA hB)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
