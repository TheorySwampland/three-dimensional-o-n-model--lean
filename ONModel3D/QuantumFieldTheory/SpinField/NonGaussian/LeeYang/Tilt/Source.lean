module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Direction

/-! The Rayleigh comparison for the weakened XY graph. Both charge signs of a nonnegative window are causal directions, the positive double charges enter through a tilt, and the marked site carries the negative charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt

open StatisticalMechanics.LeeYang
open StatisticalMechanics.PhaseDiagram
open Bridge Bridge.Prediction Bridge.Chain Bridge.Chain.Projection
open Bridge.Chain.Probe (pole pole_causal plus_signal minus_signal)
open Truncation (tags)
open scoped ComplexConjugate
variable {I E L : Type} [Fintype I] [Fintype E] [Fintype L]
  {g : Bridge.Graph I E} {q ψ : I → ℝ} {b : L → I → ℝ} {h p h' p' : L → ℝ} {x : I}

theorem causal_add {J : Type*} {N : ℕ+} {a : Fin N} {x y : Axis J N → ℝ}
    (hx : x ∈ causal J a) (hy : y ∈ causal J a) : x+y ∈ causal J a := by
  refine ⟨by simp [hx.1,hy.1],fun i => ⟨add_nonneg (hx.2 i).1 (hy.2 i).1,?_⟩⟩
  have hxy : (∑ j ∈ Finset.univ.erase a, x (some (i,j)) * y (some (i,j))) ≤
      x (some (i,a)) * y (some (i,a)) :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ (fun j => x (some (i,j))) (fun j => y (some (i,j)))).trans
      (mul_le_mul (Real.sqrt_le_iff.mpr (hx.2 i)) (Real.sqrt_le_iff.mpr (hy.2 i))
        (Real.sqrt_nonneg _) (hx.2 i).1)
  simp only [Pi.add_apply,add_sq,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (add_le_add (hx.2 i).2 (mul_le_mul_of_nonneg_left hxy zero_le_two)) (hy.2 i).2

theorem causal_sum {J : Type*} {N : ℕ+} {a : Fin N} {v : L → Axis J N → ℝ}
    (hv : ∀ j, v j ∈ causal J a) : (∑ j, v j) ∈ causal J a := by
  refine Finset.sum_induction v (· ∈ causal J a) (fun _ _ => causal_add) ?_ fun j _ => hv j
  exact ⟨rfl,fun i => by simp⟩

/-- The null direction reading a window with the charge sign s. -/
def ray (b q : I → ℝ) (s : ℝ) : Axis I 2 → ℝ :=
  beam (profile b q) 0 + s • beam (profile b q) 1

omit [Fintype I] in
theorem ray_none (b q : I → ℝ) (s : ℝ) : ray b q s none = 0 := by
  change beam (profile b q) (0 : Fin (2:ℕ+)) none + s * beam (profile b q) (1 : Fin (2:ℕ+)) none = 0
  rw [beam_none,beam_none,mul_zero,add_zero]

omit [Fintype I] in
theorem ray_causal {b : I → ℝ} (hb : 0 ≤ b) (q : I → ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    ray b q s ∈ causal I 0 :=
  causal_beam (profile_nonneg hb q) (by decide) hs

omit [Fintype I] in
theorem point_eq (σ : I → Spin 2) (i : I) :
    ((XY.points I σ i):ℂ) = (↑((σ i).val 0) : ℂ)+Complex.I*↑((σ i).val 1) := by
  apply Complex.ext
  · simpa using! Residence.re_point (σ i)
  · simpa using! Harmonic.Magnetic.im_point (σ i)

theorem ray_plus (b q : I → ℝ) (σ : I → Spin 2) :
    signal 0 (ray b q 1) σ = -Complex.I * planar b q (XY.points I σ) := by
  rw [ray,signal_add,signal_smul,signal_beam,signal_beam,phase,ite_eq_left rfl,phase,
    ite_eq_right (by decide),planar,Complex.ofReal_one,one_mul,one_mul,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Clone.amplitude,point_eq,profile,Complex.ofReal_mul]
  linear_combination ((b i:ℂ)*Real.sqrt (q i)*(σ i).val 1) * Complex.I_sq

theorem ray_minus (b q : I → ℝ) (σ : I → Spin 2) :
    signal 0 (ray b q (-1)) σ = -Complex.I * conj (planar b q (XY.points I σ)) := by
  rw [ray,signal_add,signal_smul,signal_beam,signal_beam,phase,ite_eq_left rfl,phase,
    ite_eq_right (by decide),planar,map_sum,one_mul,Finset.mul_sum,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Clone.amplitude,point_eq,profile,Complex.ofReal_mul]
  simp only [map_mul,map_add,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,
    Complex.ofReal_one]
  linear_combination -((b i:ℂ)*Real.sqrt (q i)*(σ i).val 1) * Complex.I_sq

/-- The complex source with independent amplitudes of the two charges of each window. -/
def source (b : L → I → ℝ) (q : I → ℝ) (h p : L → ℝ) (z : I → Circle) : ℂ :=
  ∑ j, ((h j:ℂ) * planar (b j) q z + (p j:ℂ) * conj (planar (b j) q z))

def base (b : L → I → ℝ) (q : I → ℝ) (h p : L → ℝ) : Axis I 2 → ℝ :=
  ∑ j, (h j • ray (b j) q 1 + p j • ray (b j) q (-1))

omit [Fintype I] in
theorem base_none (b : L → I → ℝ) (q : I → ℝ) (h p : L → ℝ) : base b q h p none = 0 := by
  refine Finset.sum_induction _ (fun v : Axis I 2 → ℝ => v none = 0)
    (fun u v hu hv => ?_) rfl fun j _ => ?_
  · change u none + v none = 0
    rw [hu,hv,add_zero]
  change h j * ray (b j) q 1 none + p j * ray (b j) q (-1) none = 0
  rw [ray_none,ray_none,mul_zero,mul_zero,add_zero]

omit [Fintype I] in
theorem base_causal (hb : ∀ j, 0 ≤ b j) (q : I → ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) :
    base b q h p ∈ causal I 0 :=
  causal_sum fun j => causal_add (scale_causal (ray_causal (hb j) q (by simp)) (hh j))
    (scale_causal (ray_causal (hb j) q (by simp)) (hp j))

theorem base_signal (b : L → I → ℝ) (q : I → ℝ) (h p : L → ℝ) (σ : I → Spin 2) :
    signal 0 (base b q h p) σ = -Complex.I * source b q h p (XY.points I σ) := by
  have hs (S : Finset L) : signal 0 (∑ j ∈ S, (h j • ray (b j) q 1 + p j • ray (b j) q (-1))) σ =
      -Complex.I * ∑ j ∈ S, ((h j:ℂ) * planar (b j) q (XY.points I σ) +
        (p j:ℂ) * conj (planar (b j) q (XY.points I σ))) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [signal_eq_sum]
    | insert j S hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,signal_add,signal_add,signal_smul,
        signal_smul,ray_plus,ray_minus,ih]
      ring
  exact hs Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt
end
