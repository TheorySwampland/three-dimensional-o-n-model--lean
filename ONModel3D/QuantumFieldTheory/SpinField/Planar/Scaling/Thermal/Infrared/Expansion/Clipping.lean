module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Back

/-! A quantitative clipping height for the predicted wall.
The energy used here is determined by the backward price, before
any projection of the limiting insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Uniqueness.Rank.Radial.Projection (Separates project project_pair)
open scoped Topology InnerProductSpace

open Magnify (Ready Rate)
open Correlation (tick tick_unit tick_add)
open Stress.Fixed.Construction.Trim (clip clip_error)

variable {L : ℕ → Row} {G : ℝ → ℝ} {H : Dipole} {r S z : ℕ → ℝ}
    {Δ p C M K : ℝ} {n j k : ℕ}

structure Trial (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (r S z : ℕ → ℝ)
    (Δ p C M K : ℝ) (n : ℕ) : Prop where
  rate : Rate L S Δ K n
  ready : ∀ᶠ i in atTop, Ready (L i) C M
  large : Tendsto S atTop atTop
  inner : ∀ i, 1 ≤ r i
  small : Tendsto (fun i => r i / S i) atTop (𝓝 0)
  positive : ∀ i, 0 < z i
  inside : H.Inside
  lower : 0 < M
  one : 1 ≤ K
  back : ∀ j b, price p j < b → ∀ᶠ i in atTop, Infrared.back L G H r S z j i < b

def loss (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (r S z : ℕ → ℝ)
    (j : ℕ) (T : ℝ) (i : ℕ) :=
  let X := layer L G H r S z j 1 i
  ∫ σ, |X σ - clipped T X σ| ∂(L i).state.toMeasure

def height (M K p : ℝ) (j : ℕ) := M*K * (2 * price p j)

theorem height_pos (hm : 0 < M) (hk : 1 ≤ K) (p : ℝ) (j : ℕ) :
    0 < height M K p j :=
  mul_pos (mul_pos hm (one_pos.trans_le hk)) (mul_pos two_pos (price_pos _ _))

theorem Trial.clipping (h : Trial L G H r S z Δ p C M K n)
    (j : ℕ) (hk : max 7 n ≤ k) :
    ∀ᶠ i in atTop, loss L G H r S z j (height M K p (j+k)) i ≤
      height M K p (j+k) * price (-(4*Δ)) k := by
  have hr := h.rate _ (show 0 < ((2:ℝ)^(j+k))⁻¹ by positivity) k ((le_max_right ..).trans hk)
  have hb := h.back (j+k) _ (lt_two_mul_self (price_pos p (j+k)))
  have ht := height_pos h.lower h.one p (j+k)
  filter_upwards [h.ready,Magnify.small_radius h.large h.inner h.small (j+k),hr,hb]
    with i hi hu he hw
  have hv := hi.high h.lower h.one G h.inside hu.1 hu.2 ((le_max_left ..).trans hk)
    (h.positive i).le he hw.le
  have hh : 2^k * (((2:ℝ)^(j+k))⁻¹*S i) = 1 * (((2:ℝ)^j)⁻¹*S i) := by
    rw [pow_add]
    field_simp
  rw [hh] at hv
  change (∫ σ, |layer L G H r S z j 1 i σ - clip (height M K p (j+k))
    (layer L G H r S z j 1 i σ)| ∂(L i).state.toMeasure) ≤ _
  simp only [clip_error ht.le]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion
end
