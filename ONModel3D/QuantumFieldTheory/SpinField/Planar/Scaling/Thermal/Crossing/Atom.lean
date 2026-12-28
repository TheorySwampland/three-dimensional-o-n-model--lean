module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Floor

/-! No spectral atom at twice the magnetic dimension. Markov's
inequality tests the closed interval, including its upper endpoint.
Only the vanishing of the same-sign double collision is required in
addition to the real moment, Wick and four-point hypotheses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction NonGaussian.Pairing Filter MeasureTheory
open Collision (DoubleCollision)
open Spectrum
open scoped Topology ENNReal

namespace Atom

private theorem sublevel {ν : Measure (ℝ × ℕ)} {p r : ℝ} (hr : 0 < r) (hu : r ≤ 1)
    (hi : Integrable (fun x => r ^ x.1) ν) :
    ν {x | x.1 ≤ p} ≠ ∞ ∧ ν.real {x | x.1 ≤ p} ≤ (∫ x, r ^ x.1 ∂ν) / r ^ p := by
  have hp := Real.rpow_pos_of_pos hr p
  have he : {x : ℝ × ℕ | x.1 ≤ p} ⊆ {x : ℝ × ℕ | r ^ p ≤ r ^ x.1} :=
    fun _ hx => Real.rpow_le_rpow_of_exponent_ge hr hu hx
  have hfin := hi.measure_ge_lt_top hp
  refine ⟨((measure_mono he).trans_lt hfin).ne, ?_⟩
  rw [le_div_iff₀' hp]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono he hfin.ne) hp.le).trans
    (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x : ℝ × ℕ => (Real.rpow_pos_of_pos hr x.1).le) hi _)

theorem vanishing {ν : Measure (ℝ × ℕ)} {p : ℝ} {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (h : ∀ n, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Integrable (fun x => r ^ x.1) ν ∧
      (∫ x, r ^ x.1 ∂ν) / r ^ p ≤ f n) : ν {x | x.1 ≤ p} = 0 := by
  have he (n : ℕ) : ν {x | x.1 ≤ p} ≠ ∞ ∧ ν.real {x | x.1 ≤ p} ≤ f n := by
    obtain ⟨r,hr,hu,hi,hb⟩ := h n
    have ht := sublevel (p := p) hr hu hi
    exact ⟨ht.1, ht.2.trans hb⟩
  apply (measureReal_eq_zero_iff (he 0).1).mp
  exact le_antisymm (ge_of_tendsto hf (Eventually.of_forall fun i => (he i).2))
    measureReal_nonneg

end Atom

namespace Resolution

variable {σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ : ℝ} {μ : Spectrum}

theorem closed_band_zero (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hw : WordBound σ) (hc : Conformal K Δ)
    (hu : K 2 ![0,0] ![0,Pi.single 0 1] = 1) (hd : DoubleCollision σ)
    (g : Sector) (hg : g ≠ .odd) : μ g {x | x.1 ≤ 2 * Δ} = 0 := by
  let r (n : ℕ) : ℝ := (1/2 : ℝ)^n * (1/2)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hb (n : ℕ) : r n < 1 := by
    unfold r
    rw [← pow_succ]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have ht : Tendsto r atTop (𝓝 0) := by
    simpa only [r, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).mul_const (1/2)
  apply Atom.vanishing (Atom.charged_zero h hm hk hc hd hr hb ht)
  intro n
  have hp := sq_pos_of_pos (hr n)
  have hl := pow_lt_one₀ (hr n).le (hb n) (by decide : (2:ℕ) ≠ 0)
  refine ⟨r n ^ 2, hp, hl.le, h.axis_integrable hp hl g, ?_⟩
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hp _).le
  rw [← Complex.ofReal_pow]
  cases g
  · exact Atom.axis_le h hm hk hw hc hu hp hl
  · exact (hg rfl).elim
  · simp only [value, reduceCtorEq, ite_false, zero_add, partialWave_real hp, le_rfl]

theorem no_atom (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hw : WordBound σ) (hc : Conformal K Δ)
    (hu : K 2 ![0,0] ![0,Pi.single 0 1] = 1) (hd : DoubleCollision σ) :
    μ .singlet {(2*Δ,0)} = 0 :=
  measure_mono_null (Set.singleton_subset_iff.mpr (show 2*Δ ≤ 2*Δ from le_rfl))
    (h.closed_band_zero hm hk hw hc hu hd .singlet (by decide))

end Resolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
