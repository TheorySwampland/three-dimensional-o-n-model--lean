module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Sharp.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Isometry.Rectangle
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Sharp.Geometry
import Mathlib.Tactic.Linarith

/-! Choose reflection lines in both spatial directions for the same two lattice readings. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open Filter Real UniqueCFT.Entropy
open Crossing (R₀)
open Light (Patch)
open Light.Plane (InRect nested rectangle rowOn samplePoint)
open Recovery.Plane.Sheet.Mirror (OnSide place_coordinate)
open Symmetry (Flip)

private theorem cuts {U : Ultrafilter ℕ} {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {l r g : ℝ} (hg : 0 < g) (hgap : g < r-l) :
    ∃ (m n : ℕ → ℤ) (D : ℝ), ∀ᶠ i in U,
      |(m i : ℝ)| ≤ D * exp (t i) ∧ 2*g*R₀ t i ≤ ((n i-m i).toNat : ℝ) ∧ m i ≤ n i ∧
      (∀ x : ℤ, (x : ℝ) ≤ l*exp (t i) → x ≤ m i-1) ∧
      (∀ x : ℤ, r*exp (t i) ≤ (x : ℝ) → n i+1 ≤ x) := by
  let m (i : ℕ) : ℤ := ⌈l * exp (t i)⌉ + 1
  let n (i : ℕ) : ℤ := ⌊r * exp (t i)⌋ - 1
  have hExp := tendsto_exp_atTop.comp ht
  have hspace : 0 < r-l-g := sub_pos.mpr hgap
  refine ⟨m, n, |l| + 2, ?_⟩
  filter_upwards [hExp.eventually_ge_atTop 2,
    hExp.eventually_ge_atTop ((4+2*g)/(r-l-g))] with i hlarge hbig
  let E := exp (t i)
  have hE : 0 < E := exp_pos _
  have hm₁ : l*E ≤ (m i : ℝ) := by
    have h := Int.le_ceil (l*E)
    simp only [m, Int.cast_add, Int.cast_one]
    linarith only [h]
  have hm₂ : (m i : ℝ) ≤ l*E+2 := by
    have h := Int.ceil_lt_add_one (l*E)
    simp only [m, Int.cast_add, Int.cast_one]
    linarith only [h]
  have hn₁ : r*E-2 ≤ (n i : ℝ) := by
    have h := Int.sub_one_lt_floor (r*E)
    simp only [n, Int.cast_sub, Int.cast_one]
    linarith only [h]
  have hbig' : 4+2*g ≤ E*(r-l-g) := (div_le_iff₀ hspace).mp hbig
  have hgap' : 2*g*(E/2+1) ≤ (n i : ℝ)-(m i : ℝ) := by
    linarith only [hm₂, hn₁, hbig']
  have hmn : m i ≤ n i := by
    have hnon : 0 ≤ 2*g*(E/2+1) := by positivity
    exact_mod_cast (show (m i : ℝ) ≤ (n i : ℝ) by linarith only [hnon, hgap'])
  have hNat : ((n i-m i).toNat : ℝ) = (n i : ℝ)-(m i : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hmn)
  have hR : R₀ t i ≤ E/2+1 := by
    change (⌊E/2⌋₊ : ℝ) + 1 ≤ E/2+1
    exact add_le_add (Nat.floor_le (show 0 ≤ E/2 by positivity)) le_rfl
  refine ⟨?_, ?_, hmn, ?_, ?_⟩
  · apply abs_le.mpr
    change 2 ≤ E at hlarge
    constructor
    · have h := mul_le_mul_of_nonneg_right (neg_abs_le l) hE.le
      linarith only [h, hm₁, hE]
    · have h := mul_le_mul_of_nonneg_right (le_abs_self l) hE.le
      linarith only [h, hm₂, hlarge]
  · rw [hNat]
    exact (mul_le_mul_of_nonneg_left hR (show 0 ≤ 2*g by positivity)).trans hgap'
  · intro x hx
    change x ≤ ⌈l*E⌉ + 1 - 1
    rw [add_sub_cancel_right]
    exact_mod_cast hx.trans (Int.le_ceil (l*E))
  · intro x hx
    change ⌊r*E⌋ - 1 + 1 ≤ x
    rw [sub_add_cancel]
    exact_mod_cast (Int.floor_le (r*E)).trans hx

private theorem sample_swap (t : ℕ → ℝ) (i : ℕ) (x : Sweep.Site) :
    (samplePoint t i x).im * exp (t i) = (Flip.swap.site x 0 : ℝ) := by
  change (Flip.swap.plane (samplePoint t i x)).re * exp (t i) = (Flip.swap.site x 0 : ℝ)
  rw [Flip.plane_samplePoint, Sharp.sample_real]

theorem geometry {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)
    {a b c d : ℂ} {g j : ℝ} (hg : 0 < g) (hj : 0 < j)
    (hab : g < c.re - b.re) (hcd : j < c.im - b.im)
    {P Q : Patch} {X Y : Light.Ultra.operators Light.Wave.Layer}
    (hP : InRect (nested U W) t (rectangle a b) P)
    (hQ : InRect (nested U W) t (rectangle c d) Q)
    (hX : Light.Wave.On (nested U W) P X) (hY : Light.Wave.On (nested U W) Q Y) :
    ∃ (m n u v : ℕ → ℤ) (D E : ℝ), ∀ᶠ i in U,
      |(m i : ℝ)| ≤ D*exp (t i) ∧ |(u i : ℝ)| ≤ E*exp (t i) ∧
      2*g*R₀ t i ≤ ((n i-m i).toNat : ℝ) ∧ 2*j*R₀ t i ≤ ((v i-u i).toNat : ℝ) ∧
      m i ≤ n i ∧ u i ≤ v i ∧ ∃ B C : Finset Sweep.Site, rowOn W X i B ∧ rowOn W Y i C ∧
        OnSide 0 false (m i) B ∧ OnSide 0 true (n i) C ∧
        OnSide 0 false (u i) (B.map Flip.swap.site.toEmbedding) ∧
        OnSide 0 true (v i) (C.map Flip.swap.site.toEmbedding) := by
  obtain ⟨a₀, b₀, hpSub, hp⟩ := hP
  obtain ⟨c₀, d₀, hqSub, hq⟩ := hQ
  have hpRow := Light.Edge.rowOn_of_window hW (Light.Plane.compact_rectangle a b)
    (hp.mono fun _ hi x hx => hpSub (hi x hx)) hX
  have hqRow := Light.Edge.rowOn_of_window hW (Light.Plane.compact_rectangle c d)
    (hq.mono fun _ hi x hx => hqSub (hi x hx)) hY
  obtain ⟨m, n, D, hm⟩ := cuts ht hg hab
  obtain ⟨u, v, E, hu⟩ := cuts ht hj hcd
  refine ⟨m, n, u, v, D, E, ?_⟩
  filter_upwards [hpRow, hqRow, hm, hu] with i hpᵢ hqᵢ hmᵢ huᵢ
  obtain ⟨hD, hgᵢ, hmn, hmₗ, hnᵣ⟩ := hmᵢ
  obtain ⟨hE, hjᵢ, huv, huₗ, hvᵣ⟩ := huᵢ
  have hleft (x : Sweep.Site) (hx : x ∈ Light.Edge.region t i a b) :=
    Light.Plane.mem_rectangle.mp ((Light.Edge.mem_region t i a b x).mp hx)
  have hright (x : Sweep.Site) (hx : x ∈ Light.Edge.region t i c d) :=
    Light.Plane.mem_rectangle.mp ((Light.Edge.mem_region t i c d x).mp hx)
  refine ⟨hD, hE, hgᵢ, hjᵢ, hmn, huv,
    ⟨Light.Edge.region t i a b, Light.Edge.region t i c d, hpᵢ, hqᵢ, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    have h := mul_le_mul_of_nonneg_right (hleft x hx).2.1 (exp_pos (t i)).le
    rw [Sharp.sample_real] at h
    change Equator.Plane.place x (0 : Fin 2).succ ≤ m i - 1
    rw [place_coordinate]
    exact hmₗ _ h
  · intro x hx
    have h := mul_le_mul_of_nonneg_right
      (hright x hx).1.1 (exp_pos (t i)).le
    rw [Sharp.sample_real] at h
    change n i + 1 ≤ Equator.Plane.place x (0 : Fin 2).succ
    rw [place_coordinate]
    exact hnᵣ _ h
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have h := mul_le_mul_of_nonneg_right (hleft x hx).2.2 (exp_pos (t i)).le
    rw [sample_swap] at h
    change Equator.Plane.place (Flip.swap.site x) (0 : Fin 2).succ ≤ u i - 1
    rw [place_coordinate]
    exact huₗ _ h
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have h := mul_le_mul_of_nonneg_right
      (hright x hx).1.2 (exp_pos (t i)).le
    rw [sample_swap] at h
    change v i + 1 ≤ Equator.Plane.place (Flip.swap.site x) (0 : Fin 2).succ
    rw [place_coordinate]
    exact hvᵣ _ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
