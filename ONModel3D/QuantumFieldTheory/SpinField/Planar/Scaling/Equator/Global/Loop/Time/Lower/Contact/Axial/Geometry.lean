module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.WholeSample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Axis.Offset
import Mathlib.Tactic.Linarith

/-! Use two lattice reflection lines to separate ordered rectangular readings. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Filter Real UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (InRect nested rectangle rowOn samplePoint speed)
open Recovery.Plane.Sheet.Mirror (OnSide place_coordinate)

private theorem sample_real (t : ℕ → ℝ) (i : ℕ) (x : Sweep.Site) :
    (samplePoint t i x).re * exp (t i) = (x 0 : ℝ) := by
  rw [samplePoint, Complex.smul_re, smul_eq_mul, Sweep.embed_re, exp_neg,
    mul_comm ((exp (t i))⁻¹), mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', mul_one]

theorem axial_geometry {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)
    {a b c d : ℂ} (hab : b.re < c.re) {P Q : Patch} {X Y : Light.Ultra.operators Light.Wave.Layer}
    (hP : InRect (nested U W) t (rectangle a b) P)
    (hQ : InRect (nested U W) t (rectangle c d) Q)
    (hX : Light.Wave.On (nested U W) P X) (hY : Light.Wave.On (nested U W) Q Y) :
    ∃ (m n : ℕ → ℤ) (D : ℝ), ∀ᶠ i in U,
      |(m i : ℝ)| ≤ D * exp (t i) ∧ ((c.re - b.re)/4) * R₀ t i ≤ ((n i - m i).toNat : ℝ) ∧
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
  have hgap₀ : 0 < c.re - b.re := sub_pos.mpr hab
  refine ⟨m, n, |b.re| + 2, ?_⟩
  filter_upwards [hpRow, hqRow, hExp.eventually_ge_atTop 2,
    hExp.eventually_ge_atTop (8 / (c.re - b.re))] with i hp_i hq_i hlarge hbig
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
  have hgapBig : 8 ≤ E * (c.re - b.re) := (div_le_iff₀ hgap₀).mp hbig
  have hgap : ((c.re - b.re)/2) * E ≤ (n i : ℝ) - (m i : ℝ) := by
    linarith only [hm₂, hn₁, hgapBig]
  have hmn : m i ≤ n i := by
    have hnon : 0 ≤ ((c.re - b.re)/2) * E := mul_nonneg (by positivity) hE.le
    exact_mod_cast (show (m i : ℝ) ≤ (n i : ℝ) by linarith only [hnon, hgap])
  have hNat : ((n i - m i).toNat : ℝ) = (n i : ℝ) - (m i : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hmn)
  have hR : R₀ t i ≤ E := by
    change (⌊E/2⌋₊ : ℝ) + 1 ≤ E
    have hfloor : (⌊E/2⌋₊ : ℝ) ≤ E/2 := Nat.floor_le (by positivity)
    change 2 ≤ E at hlarge
    linarith only [hfloor, hlarge]
  refine ⟨?_, ?_, hmn, ⟨_, _, hp_i, hq_i, ?_, ?_⟩⟩
  · apply abs_le.mpr
    change 2 ≤ E at hlarge
    constructor
    · have h := mul_le_mul_of_nonneg_right (neg_abs_le b.re) hE.le
      linarith only [h, hm₁, hE]
    · have h := mul_le_mul_of_nonneg_right (le_abs_self b.re) hE.le
      linarith only [h, hm₂, hlarge]
  · rw [hNat]
    calc
      _ ≤ ((c.re - b.re)/4) * E := mul_le_mul_of_nonneg_left hR (by positivity)
      _ ≤ ((c.re - b.re)/2) * E := mul_le_mul_of_nonneg_right (by linarith only [hgap₀]) hE.le
      _ ≤ _ := hgap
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
