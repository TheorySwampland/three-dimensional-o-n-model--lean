module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.WholeSample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Axis.Offset
import Mathlib.Tactic.Linarith

/-! Use two lattice reflection lines to separate ordered rectangular readings at any strictly smaller macroscopic distance. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp

open Filter Real UniqueCFT.Entropy
open Crossing (R₀)
open Light (Patch)
open Light.Plane (InRect nested rectangle rowOn samplePoint)
open Recovery.Plane.Sheet.Mirror (OnSide place_coordinate)

private theorem sample_real (t : ℕ → ℝ) (i : ℕ) (x : Sweep.Site) :
    (samplePoint t i x).re * exp (t i) = (x 0 : ℝ) := by
  rw [samplePoint, Complex.smul_re, smul_eq_mul, Sweep.embed_re, exp_neg,
    mul_comm ((exp (t i))⁻¹), mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', mul_one]

theorem geometry {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)
    {a b c d : ℂ} {g : ℝ} (hg : 0 < g) (hab : g < c.re - b.re)
    {P Q : Patch} {X Y : Light.Ultra.operators Light.Wave.Layer}
    (hP : InRect (nested U W) t (rectangle a b) P)
    (hQ : InRect (nested U W) t (rectangle c d) Q)
    (hX : Light.Wave.On (nested U W) P X) (hY : Light.Wave.On (nested U W) Q Y) :
    ∃ (m n : ℕ → ℤ) (D : ℝ), ∀ᶠ i in U,
      |(m i : ℝ)| ≤ D * exp (t i) ∧ 2 * g * R₀ t i ≤ ((n i - m i).toNat : ℝ) ∧
      m i ≤ n i ∧ ∃ B C : Finset Sweep.Site, rowOn W X i B ∧ rowOn W Y i C ∧
        OnSide 0 false (m i) B ∧ OnSide 0 true (n i) C := by
  obtain ⟨a₀, b₀, hpSub, hp⟩ := hP
  obtain ⟨c₀, d₀, hqSub, hq⟩ := hQ
  have hpRow := Light.Edge.rowOn_of_window hW (Light.Plane.compact_rectangle a b)
    (hp.mono fun _ hi x hx => hpSub (hi x hx)) hX
  have hqRow := Light.Edge.rowOn_of_window hW (Light.Plane.compact_rectangle c d)
    (hq.mono fun _ hi x hx => hqSub (hi x hx)) hY
  let m (i : ℕ) : ℤ := ⌈b.re * exp (t i)⌉ + 1
  let n (i : ℕ) : ℤ := ⌊c.re * exp (t i)⌋ - 1
  have hExp := tendsto_exp_atTop.comp ht
  have hgap₀ : 0 < c.re - b.re - g := sub_pos.mpr hab
  refine ⟨m, n, |b.re| + 2, ?_⟩
  filter_upwards [hpRow, hqRow, hExp.eventually_ge_atTop 2,
    hExp.eventually_ge_atTop ((4 + 2*g) / (c.re - b.re - g))] with i hp_i hq_i hlarge hbig
  let E := exp (t i)
  have hE : 0 < E := exp_pos _
  have hm₁ : b.re * E ≤ (m i : ℝ) := by
    have h := Int.le_ceil (b.re * E)
    simp only [m, Int.cast_add, Int.cast_one]
    linarith only [h]
  have hm₂ : (m i : ℝ) ≤ b.re * E + 2 := by
    have h := Int.ceil_lt_add_one (b.re * E)
    simp only [m, Int.cast_add, Int.cast_one]
    linarith only [h]
  have hn₁ : c.re * E - 2 ≤ (n i : ℝ) := by
    have h := Int.sub_one_lt_floor (c.re * E)
    simp only [n, Int.cast_sub, Int.cast_one]
    linarith only [h]
  have hgapBig : 4 + 2*g ≤ E * (c.re - b.re - g) := (div_le_iff₀ hgap₀).mp hbig
  have hgap : 2*g*(E/2+1) ≤ (n i : ℝ) - (m i : ℝ) := by
    linarith only [hm₂, hn₁, hgapBig]
  have hmn : m i ≤ n i := by
    have hnon : 0 ≤ 2*g*(E/2+1) := by positivity
    exact_mod_cast (show (m i : ℝ) ≤ (n i : ℝ) by linarith only [hnon, hgap])
  have hNat : ((n i - m i).toNat : ℝ) = (n i : ℝ) - (m i : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hmn)
  have hR : R₀ t i ≤ E/2+1 := by
    change (⌊E/2⌋₊ : ℝ) + 1 ≤ E/2+1
    exact add_le_add (Nat.floor_le (show 0 ≤ E/2 by positivity)) le_rfl
  refine ⟨?_, ?_, hmn, ⟨_, _, hp_i, hq_i, ?_, ?_⟩⟩
  · apply abs_le.mpr
    change 2 ≤ E at hlarge
    constructor
    · have h := mul_le_mul_of_nonneg_right (neg_abs_le b.re) hE.le
      linarith only [h, hm₁, hE]
    · have h := mul_le_mul_of_nonneg_right (le_abs_self b.re) hE.le
      linarith only [h, hm₂, hlarge]
  · rw [hNat]
    exact (mul_le_mul_of_nonneg_left hR (show 0 ≤ 2*g by positivity)).trans hgap
  · intro x hx
    have hleft := ((Light.Plane.mem_rectangle.mp ((Light.Edge.mem_frame _ _ _ _ _).mp hx)).2).1
    have hcoord := mul_le_mul_of_nonneg_right hleft hE.le
    rw [sample_real] at hcoord
    change Equator.Plane.place x (0 : Fin 2).succ ≤ m i - 1
    rw [place_coordinate]
    change x 0 ≤ ⌈b.re * E⌉ + 1 - 1
    rw [add_sub_cancel_right]
    exact_mod_cast hcoord.trans (Int.le_ceil (b.re * E))
  · intro x hx
    have hright := ((Light.Plane.mem_rectangle.mp ((Light.Edge.mem_frame _ _ _ _ _).mp hx)).1).1
    have hcoord := mul_le_mul_of_nonneg_right hright hE.le
    rw [sample_real] at hcoord
    change n i + 1 ≤ Equator.Plane.place x (0 : Fin 2).succ
    rw [place_coordinate]
    change ⌊c.re * E⌋ - 1 + 1 ≤ x 0
    rw [sub_add_cancel]
    exact_mod_cast (Int.floor_le (c.re * E)).trans hcoord

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp
end
