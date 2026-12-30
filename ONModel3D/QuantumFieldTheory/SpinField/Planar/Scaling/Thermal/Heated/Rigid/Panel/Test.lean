module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Along
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The finite magnetic panel controls all bounded tests of a smaller
cube. Its sixth moment error on the intermediate wall is sufficient for
the first prediction on the final wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel

open Critical Filter Finset MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Arm (readCharge)
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement.Fold (polynomial)
open Stress.Fixed.Construction.Displacement.Report.Expansion (properties)
open Detect (Row prediction freeCube)
open Detect.Displacement.Report (wall support)
open Detect.Displacement.Odd (moment)
open Heat (cosine)
open Length.Weak (level level_pos)

variable {β N ε : ℝ} {ν : Collision.State} {r n R : ℕ} {u v : Site}
    {X Y : Observable} {l : Observable → ℝ}

theorem prediction_of_sixth (hr : 0 < r) (hX : Continuous X) (hε : 0 ≤ ε)
    (he : moment β r X ≤ ε^6) : prediction β X (2*r) ≤ ε := by
  let μ := freeCube β (2*r)
  have hi := (IsBoundedObservable.of_continuous hX).integrable μ
  have hi' := (IsBoundedObservable.of_continuous (hX.abs.pow 6)).integrable μ
  refine (Detect.prediction_le_integral (by omega : 0 < 2*r) hX.measurable hi).trans ?_
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hε ?_
  exact (((by decide : Even 6).convexOn_pow (𝕜 := ℝ)).map_integral_le
    (continuous_pow 6).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    hi.abs hi').trans he

theorem wall_error (hr : 0 < r) (hε : 0 ≤ ε) (hN : 0 ≤ N)
    (hl : Reader β (2*r) l) (hb : Bounded β l (2*r) N)
    (hX : Continuous X) (hx : DependsOn X (box r : Set Site))
    (he : moment β r (wall β r X) ≤ ε^6) : |l X| ≤ N * ε := by
  have hc : Continuous (wall β r X) := continuous_update _ hX
  have hd := support (β := β) hX.measurable hr hx
  rw [← hl.wall (by omega : r ≤ 2*r+1) hX]
  exact (hb _ hc (hd.mono (coe_subset.mpr (Cut.box_subset (by omega))))).trans
    (mul_le_mul_of_nonneg_left (prediction_of_sixth hr hc hε he) hN)

theorem polynomial_threshold (n : ℕ) (hε : 0 < ε) :
    ∃ s : ℕ, 2 ≤ s ∧ ∃ δ > (0:ℝ), ∀ β ν u v r R N,
      Control β ν (dipole u v) (3*r) R N (level β (3*r) ^ 2) → s ≤ 3*r →
      (2*((3*r:ℕ):ℝ)) * m β ≤ 1 → Small β ν (dipole u v) (3*r) N δ →
      ∀ Y ∈ polynomial ν n r, |outer ν (dipole u v) Y| ≤ ε*N := by
  have hA := allowance_pos n
  let d := ε / (((n:ℝ)+1)^2 * allowance n)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨s,hs,δ,hδ,ht⟩ := word_threshold n hd
  refine ⟨s,hs,δ,hδ,fun β ν u v r R N h hr hm hx Y hY => ?_⟩
  exact (polynomial_bound h.row h.pos h.reader (by omega) (mul_pos hd h.norm).le
    (ht β ν _ _ _ _ h hr hm hx) hY).trans_eq (by unfold d; field_simp)

/-- At a fixed ratio of scales, a small mean dipole response implies
smallness on every continuous bounded observable in the inner cube. -/
theorem tested (hε : 0 < ε) :
    ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧ ∀ᶠ r : ℕ in atTop,
      ∀ β ν, Row β ν → ∀ u v N, 0 < readCharge ν (dipole u v) → 0 < N →
        Reader β (48*r) (outer ν (dipole u v)) → Bounded β (outer ν (dipole u v)) (48*r) N →
        (r:ℝ) * m β ≤ θ → Small β ν (dipole u v) (12*r) N δ →
        Tested (outer ν (dipole u v)) r (ε*N) := by
  obtain ⟨n,θ,hθ,hn⟩ := Detect.Approximation.near (by decide : 17 ≤ 24) (half_pos hε)
  obtain ⟨s,hs,δ,hδ,ht⟩ := polynomial_threshold n (half_pos hε)
  refine ⟨δ,min θ (1/24),hδ,by positivity,?_⟩
  filter_upwards [hn,eventually_ge_atTop s] with r hr hr' β ν hν u v N hp hN hl hb hm hx
    X hX hd hX'
  obtain ⟨Y,hY,he⟩ := hr β ν hν (hm.trans (min_le_left ..)) X ⟨hX.measurable,hX'⟩ hd
  obtain ⟨hc,hy⟩ := properties hY
  have hm' := hm.trans (min_le_right ..)
  have ht' : Control β ν (dipole u v) (3*(4*r)) (48*r) N (level β (3*(4*r)) ^ 2) :=
    ⟨hν,hp,by omega,hN,sq_pos_of_pos (level_pos (Length.in_band hν.band) (by omega)),hl,
      fun _ _ h => h.outer hν (by omega) hN.le hb⟩
  rw [show 12*r = 3*(4*r) by omega] at hx
  have h₁ := ht β ν u v _ _ _ ht' (by omega) (by push_cast; linarith only [hm']) hx Y hY
  have hv : DependsOn (X-Y) (box (24*r) : Set Site) := by
    intro σ τ hh
    exact congrArg₂ (· - ·) ((hd.mono (coe_subset.mpr (Cut.box_subset (by omega)))) hh)
      ((hy.mono (coe_subset.mpr (Cut.box_subset (by omega)))) hh)
  have h₀ : 2 * (24*r) = 48*r := by omega
  have h₂ := wall_error (by omega : 0 < 24*r) (half_pos hε).le hN.le
    (by rw [h₀]; exact hl : Reader β (2*(24*r)) (outer ν (dipole u v)))
    (by rw [h₀]; exact hb) (hX.sub hc) hv he
  rw [hl.sub hX hc] at h₂
  have hz := abs_le.mp h₂
  have hw := abs_le.mp h₁
  exact abs_le.mpr ⟨by linarith only [hz.1,hw.1],by linarith only [hz.2,hw.2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel
