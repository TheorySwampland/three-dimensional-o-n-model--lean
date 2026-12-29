module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Sample.Displaced
import Mathlib.Tactic.Linarith

/-! Approximate finitely many displaced samples by two fixed whole-plane readings. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Light
open Light.Plane (Whole step rowOn)
open Light.Frequency (displacedSample)
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem weak_sandwich {T : ℕ → Whole ν →L[ℂ] Whole ν} {T₀ : Whole ν →L[ℂ] Whole ν}
    (hT : ∀ x y : Whole ν, Tendsto (fun d => ⟪x, T d y⟫_ℂ) atTop (𝓝 ⟪x, T₀ y⟫_ℂ))
    (A B : Whole ν →L[ℂ] Whole ν) (x y : Whole ν) :
    Tendsto (fun d => ⟪x, (A * T d * B) y⟫_ℂ) atTop (𝓝 ⟪x, (A * T₀ * B) y⟫_ℂ) := by
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left] using hT (A.adjoint x) (B y)

private theorem sample_weak_first {T : ℕ → Whole ν →L[ℂ] Whole ν} {T₀ : Whole ν →L[ℂ] Whole ν}
    (hT : ∀ x y : Whole ν, Tendsto (fun d => ⟪x, T d y⟫_ℂ) atTop (𝓝 ⟪x, T₀ y⟫_ℂ))
    (A Q : Whole ν →L[ℂ] Whole ν) (x y : Whole ν) (N : ℕ) (j : ℤ) :
    Tendsto (fun d => displacedSample A (T d) Q x y N j) atTop
      (𝓝 (displacedSample A T₀ Q x y N j)) := by
  by_cases hj : 0 ≤ j
  · simpa only [displacedSample, ite_eq_left hj, mul_assoc] using
      weak_sandwich hT (A^(N-j.natAbs)) (A^j.natAbs * Q * A^N) x y
  · simpa only [displacedSample, ite_eq_right hj, mul_assoc] using
      weak_sandwich hT (A^N * Q * A^j.natAbs) (A^(N-j.natAbs)) x y

private theorem sample_weak_second {T : ℕ → Whole ν →L[ℂ] Whole ν} {T₀ : Whole ν →L[ℂ] Whole ν}
    (hT : ∀ x y : Whole ν, Tendsto (fun d => ⟪x, T d y⟫_ℂ) atTop (𝓝 ⟪x, T₀ y⟫_ℂ))
    (A P : Whole ν →L[ℂ] Whole ν) (x y : Whole ν) (N : ℕ) (j : ℤ) :
    Tendsto (fun d => displacedSample A P (T d) x y N j) atTop
      (𝓝 (displacedSample A P T₀ x y N j)) := by
  by_cases hj : 0 ≤ j
  · simpa only [displacedSample, ite_eq_left hj, mul_assoc] using
      weak_sandwich hT (A^(N-j.natAbs) * P * A^j.natAbs) (A^N) x y
  · simpa only [displacedSample, ite_eq_right hj, mul_assoc] using
      weak_sandwich hT (A^N) (A^j.natAbs * P * A^(N-j.natAbs)) x y

theorem truncate_samples (hν : IsFreeBoundaryState betaChi ν) {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {i : ℕ} {B C : Finset Sweep.Site} {X Y : Light.Ultra.operators Light.Wave.Layer}
    (hX : rowOn W X i B) (hY : rowOn W Y i C)
    {K L : ℝ} (hK : ∀ p, ‖X.val p‖ ≤ K) (hL : ∀ p, ‖Y.val p‖ ≤ L)
    (x y : Whole ν) (M N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : Whole ν →L[ℂ] Whole ν, Edge.Fixed hν B K P ∧ Edge.Fixed hν C L Q ∧
      ∀ j : ℤ, j.natAbs ≤ M →
        ‖displacedSample (step hν) P Q x y N j -
          displacedSample (step hν) (Edge.rowWeak ν W i X) (Edge.rowWeak ν W i Y) x y N j‖ ≤ ε := by
  obtain ⟨T, hT, ht⟩ := Edge.truncations hν hW hX hK
  obtain ⟨S, hS, hs⟩ := Edge.truncations hν hW hY hL
  have hTlim := Edge.truncated_weak hν hW hK ht (fun d => Edge.Fixed.bound hν (hT d))
  have hSlim := Edge.truncated_weak hν hW hL hs (fun d => Edge.Fixed.bound hν (hS d))
  have choose_depth {f : ℕ → ℤ → ℂ} {g : ℤ → ℂ}
      (hf : ∀ j, Tendsto (fun d => f d j) atTop (𝓝 (g j))) :
      ∃ d : ℕ, ∀ j : ℤ, j.natAbs ≤ M → ‖f d j - g j‖ ≤ ε/2 := by
    let J := Finset.Icc (-(M : ℤ)) (M : ℤ)
    have hsmall (j : ℤ) (_ : j ∈ J) : ∀ᶠ d in atTop, ‖f d j - g j‖ ≤ ε/2 :=
      (Metric.tendsto_nhds.mp (hf j) (ε/2) (half_pos hε)).mono
        fun _ h => by simpa only [dist_eq_norm] using h.le
    obtain ⟨d, hd⟩ := ((eventually_all_finset J).mpr hsmall).exists
    refine ⟨d, fun j hj => hd j ?_⟩
    have hj' : |j| ≤ (M : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hj
    exact Finset.mem_Icc.mpr (abs_le.mp hj')
  obtain ⟨p, hp⟩ := choose_depth fun j =>
    sample_weak_first hTlim (step hν) (Edge.rowWeak ν W i Y) x y N j
  obtain ⟨q, hq⟩ := choose_depth fun j => sample_weak_second hSlim (step hν) (T p) x y N j
  refine ⟨T p, S q, hT p, hS q, fun j hj => ?_⟩
  calc
    _ ≤ ‖displacedSample (step hν) (T p) (S q) x y N j -
          displacedSample (step hν) (T p) (Edge.rowWeak ν W i Y) x y N j‖ +
        ‖displacedSample (step hν) (T p) (Edge.rowWeak ν W i Y) x y N j -
          displacedSample (step hν) (Edge.rowWeak ν W i X) (Edge.rowWeak ν W i Y) x y N j‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε := by linarith only [hq j hj, hp j hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
