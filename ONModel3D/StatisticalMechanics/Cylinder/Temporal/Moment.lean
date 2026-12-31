module

public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Signal
public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Orthogonal
import Mathlib.Tactic

/-! The frequency and color of each summand, and its contribution
to the diagonal covariance of the real linear test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Filter MeasureTheory
open Shape (Box Frequency fundamental residue phase reading widths)
open Mehler (Label)
open Reading (Pair Full)
open scoped ComplexConjugate Topology InnerProductSpace
variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} [NeZero M] {β ρ m A δ t : ℝ}
open Shape (mode ensemble spectrum)
open Excess (lower)

variable {i k : Fin N} {v w : Slot S} {j l : ℤ}

theorem continuous_term (m A : ℝ) (r : ℕ) (c : Full N S) (i : Fin N) (v : Slot S) (j : ℤ) :
    Continuous (term (L := L) (M := M) m A r c i v j) := by
  have h : Continuous (fun σ : Box L M → Spin N => reading L M (j,spatial v) i σ) := by
    unfold reading
    simp only [Shape.fourier_eq]
    exact (continuous_finsetSum _ fun x _ =>
      (Complex.continuous_ofReal.comp (Shape.continuous_axis i x)).mul continuous_const).div_const _
  have hh := (h.star.div_const (Real.sqrt M : ℂ)).const_mul (symbol m A r M c i v j)
  unfold term orient
  split
  · exact hh.star
  exact hh

theorem continuous_packet (m A : ℝ) (r : ℕ) (c : Full N S) (B : Finset ℤ) :
    Continuous (packet (L := L) (M := M) m A r c B) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun v _ =>
    continuous_finsetSum _ fun j _ => continuous_term m A r c i v j

private theorem mode_mean (β ρ m t : ℝ) (i : Fin N) (p : Box L M) :
    (∫ σ, mode N L β ρ m M t i p σ ∂ensemble N L β ρ m M t) = 0 := by
  have h (x : Box L M) : Continuous (fun σ => Shape.centered N L β ρ m M t i σ x) :=
    (Shape.continuous_axis i x).sub continuous_const
  unfold mode FixedCenter.Large.Spectrum.transform
  rw [integral_finsetSum]
  case hf => exact fun x _ => ((Complex.continuous_ofReal.comp (h x)).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [integral_mul_const,integral_complex_ofReal]
  unfold Shape.centered
  rw [integral_sub ((Shape.continuous_axis i x).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (integrable_const _),Shape.axis_mean]
  simp

private theorem indexed (h : Fits L S) (hj : j ∈ times L M) (β ρ m A t : ℝ)
    (r : ℕ) (c : Full N S) (i : Fin N) (v : Slot S) :
    ∃ d : ℂ, ∀ σ : Box L M → Spin N, term m A r c i v j σ =
      d * mode N L β ρ m M t i (point L M v j) σ := by
  by_cases hz : (j,spatial v) = (0:Frequency)
  · refine ⟨0,fun σ => ?_⟩
    simp [term,orient,symbol_zero m A r M c i hz]
  refine ⟨orient v (symbol m A r M c i v j) /
    (L.val * Real.sqrt (Shape.volume L M) : ℝ) / Real.sqrt M,fun σ => ?_⟩
  rw [term,level,Shape.reading_centered (h.fundamental hj) hz β ρ m t]
  unfold orient point
  split
  · rw [map_mul,map_div₀,starRingEnd_self_apply,Complex.conj_ofReal]
    unfold mode Shape.fourier
    ring
  rw [mode_neg,map_div₀,Complex.conj_ofReal]
  unfold mode Shape.fourier
  ring

theorem term_mean (h : Fits L S) (hj : j ∈ times L M) (β ρ m A t : ℝ)
    (r : ℕ) (c : Full N S) (i : Fin N) (v : Slot S) :
    (∫ σ, term m A r c i v j σ ∂ensemble N L β ρ m M t) = 0 := by
  obtain ⟨d,hd⟩ := indexed h hj β ρ m A t r c i v
  simp_rw [hd,integral_const_mul,mode_mean,mul_zero]

theorem term_off (h : Fits L S) (hj : j ∈ times L M) (hl : l ∈ times L M)
    (hne : (i,v,j) ≠ (k,w,l)) (β ρ m A t : ℝ) (r : ℕ) (c : Full N S) :
    (∫ σ, term m A r c i v j σ * conj (term m A r c k w l σ) ∂ensemble N L β ρ m M t) = 0 := by
  obtain ⟨a,ha⟩ := indexed h hj β ρ m A t r c i v
  obtain ⟨b,hb⟩ := indexed h hl β ρ m A t r c k w
  have hn : ¬(i = k ∧ point L M v j = point L M w l) :=
    fun e => hne (Prod.ext e.1 (Prod.ext (h.injective hj hl e.2).1 (h.injective hj hl e.2).2))
  simp only [ha,hb,map_mul,mul_mul_mul_comm a _ (conj b),integral_const_mul,
    orthogonal,ite_eq_right hn,mul_zero]

private theorem orient_norm (v : Slot S) (z : ℂ) : ‖orient v z‖ = ‖z‖ := by
  unfold orient
  split <;> simp

theorem term_square (h : Fits L S) (hj : j ∈ times L M) (β A δ : ℝ)
    (hρ : 0 < ρ) (hm : 0 < m) (r : ℕ) (c : Full N S) (i : Fin N) (v : Slot S) :
    (∫ σ, ‖term m A r c i v j σ‖^2 ∂ensemble N L β ρ m M (lower δ L)) =
      ‖symbol m A r M c i v j‖ ^ 2 / (M:ℝ) * (m^2/ρ) *
        Sum.spectral N L β ρ m M δ i (spatial v) j := by
  by_cases hz : (j,spatial v) = (0 : Frequency)
  · simp [term,orient_norm,symbol_zero m A r M c i hz]
  have hf := h.fundamental (v := v) hj
  simp only [term,orient_norm,level,norm_mul,norm_div,Complex.norm_conj,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,div_pow,
    Real.sq_sqrt (Nat.cast_nonneg M),integral_const_mul,integral_div]
  simp_rw [← Complex.normSq_eq_norm_sq,Shape.reading_square hf hz]
  rw [Sum.spectral_apply hf hz,Shape.scaledSpectrum,Complex.normSq_eq_norm_sq]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end
