module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Estimate
public import Mathlib.Order.Filter.Curry

/-! The displacement size tends to zero after the mesh. The
quotients can use different directions at every step of the limit,
and retain a common polynomial price at every fixed radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter NonGaussian
open scoped Topology
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg prediction_smul)
open Stress.Fixed.Construction.Displacement (inBox_bounded)
open StatisticalMechanics.PhaseDiagram.XY (freeState)

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
    {X : ι → Observable} {p n : ℕ} {C : ℝ} {s : κ → ℝ}

private theorem normalize {L w : ℕ} {a t b N E : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hb : 0 ≤ b) (hn : 0 < N) (he : 0 < E)
    (hw : (w:ℝ) ≤ a*N) (hl : t*N ≤ 2*L)
    (h : (L:ℝ)^(p+n) * b ≤ (w:ℝ)^n * (N^p*E)) :
    t^(p+n) * (a⁻¹^n*b) ≤ 2^(p+n)*E := by
  apply le_of_mul_le_mul_left _ (show 0 < N^(p+n) by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hw n) (by positivity)))
    (by positivity : 0 ≤ 2^(p+n) * a⁻¹^n)
  calc
    _ = (t*N)^(p+n) * (a⁻¹^n*b) := by rw [mul_pow]; ring
    _ ≤ (2*(L:ℝ))^(p+n) * (a⁻¹^n*b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl _) (by positivity)
    _ = 2^(p+n)*a⁻¹^n*((L:ℝ)^(p+n)*b) := by rw [mul_pow]; ring
    _ ≤ _ := h₁
    _ = _ := by
      rw [mul_pow,pow_add N,inv_pow]
      field_simp

theorem Widths.quotient (h : Widths l N p C X) (ht : Current.BoundedTwist)
    (hn : Tendsto N l atTop) (hc : 0 < C)
    (hs : Tendsto s m (𝓝 0)) (hp : ∀ᶠ j in m, 0 < s j)
    (n : ℕ) (I : κ → ι → List Site)
    (hi : ∀ᶠ j in m, ∀ᶠ i in l, (I j i).length = n ∧
      ∀ u ∈ I j i, u ∈ box ⌊s j*N i⌋₊) :
    ∃ K > (0:ℝ), Widths (m.curry l) (fun z => N z.2) (p+n) K
      (fun z => (s z.1)⁻¹^n • jumps (I z.1 z.2) (X z.2)) := by
  obtain ⟨E,hE,he⟩ := h.displaced ht hn hc n
  refine ⟨2^(p+n)*E,by positivity,fun t h₁ h₂ => eventually_curry_iff.mpr ?_⟩
  have h₃ := hs.const_mul ((16:ℝ)*(n+1))
  rw [mul_zero] at h₃
  filter_upwards [hp,hi,hs.eventually_le_const zero_lt_one,h₃.eventually_le_const h₁]
    with j hj hi' hu hj'
  have hg := (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop h₁
  filter_upwards [h _ hj hu,he _ hj hu,hi',hn.eventually (eventually_gt_atTop 0),
    hg.eventually_ge_atTop 2] with i hx he' hu' hN h₄
  let w := ⌊s j*N i⌋₊
  let L := ⌊t*N i⌋₊
  have hw : (w:ℝ) ≤ s j*N i := Nat.floor_le (by positivity)
  have hl : 16*(n+1)*w ≤ L := by
    apply (Nat.le_floor_iff (by positivity : (0:ℝ) ≤ t*N i)).mpr
    push_cast
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans
      ((mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg _)))
  have hL : L ≤ N i := Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg _) h₂)
  have hl' : t*N i ≤ 2*(L:ℝ) := by
    change 2 ≤ t*N i at h₄
    have h₅ : t*N i < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  obtain ⟨hX,hx,_⟩ := hx
  have hz := jumps_inside (inBox_bounded (freeState betaChi) hX hx) hu'.2
  have hv : w+(I j i).length*w ≤ L := by
    rw [hu'.1]
    rw [mul_assoc,add_mul,one_mul] at hl
    omega
  refine ⟨(jumps_bounded hX _).smul _,(hz.enlarge hv).smul _ |>.dependsOn,?_⟩
  rw [prediction_smul,abs_of_nonneg (by positivity : 0 ≤ (s j)⁻¹^n)]
  exact normalize hj h₁ (prediction_nonneg ..) (Nat.cast_pos.mpr hN) hE hw hl'
    (he' L hl hL _ hu'.1 hu'.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
