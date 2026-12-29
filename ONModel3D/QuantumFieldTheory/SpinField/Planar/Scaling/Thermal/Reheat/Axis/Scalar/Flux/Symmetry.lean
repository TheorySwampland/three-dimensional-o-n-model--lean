module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Ward

/-! Exchanging the magnetic legs and inverting around their midpoint
relates the two contact germs at the same shell radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter QFTInfra.Foundation
open Equator.Rigid (line)
open NonGaussian.Harmonic.Pair (axisPoint)
open Stress.Fixed.Gap.Visitor (unitShell)
open Stress.Geometry (radius_neg radius_smul)
open scoped Topology

def PairSwap (F : Entries) (r : ℝ) : Prop :=
  ∀ x : Point 2, x ≠ 0 → x ≠ axisPoint r → ∀ i j,
    F 2 (fun _ => 0) ![axisPoint r, 0] i j x = pairTensor F r i j x

variable {F : Entries} {Q : FieldLaw 2} {r : ℝ}

theorem PairLaw.reflect (L : PairLaw F r) (hs : PairSwap F r)
    {x : Point 2} (hx : x ≠ 0) (hp : x ≠ axisPoint r) (i j : Fin 3) :
    pairTensor F r i j (axisPoint r - x) = pairTensor F r i j x := by
  have hframe : (fun k : Fin 2 =>
      (-1 : Stress.Tensor).mulVec (![0, axisPoint r] k - (0 : Point 2)) + axisPoint r) =
        ![axisPoint r, 0] := by
    funext k
    fin_cases k <;> simp [Matrix.neg_mulVec]
  have hsum : (∑ a, ∑ b, (-1 : Stress.Tensor) i a * (-1 : Stress.Tensor) j b *
      pairTensor F r a b x) = pairTensor F r i j x := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · intro a _ ha
      simp [Matrix.one_apply, Ne.symm ha]
    · simp
  have he := L.turns (-1) (by simp) 0 (axisPoint r) x hx hp i j
  rw [hframe, hsum] at he
  simp only [sub_zero, Matrix.neg_mulVec, Matrix.one_mulVec, neg_add_eq_sub] at he
  exact (hs _ (sub_ne_zero.mpr hp.symm) (by simpa using hx) i j).symm.trans he

private theorem blowUp_reflect
    (h : ∀ x : Point 2, x ≠ 0 → x ≠ axisPoint r → ∀ i j,
      pairTensor F r i j (axisPoint r - x) = pairTensor F r i j x)
    (hr : 0 < r) {s : ℝ} (hs : 0 < s) (hb : 2*s < r)
    {u : Point 2} (hu : -u ∈ unitShell) (i j : Fin 3) :
    blowUp (pairTensor F r) (axisPoint r) s i j u =
      blowUp (pairTensor F r) 0 s i j (-u) := by
  have h₀ : s • (-u) ≠ 0 := by
    apply smul_ne_zero hs.ne'
    intro hzero
    have hl := hu.1
    rw [hzero] at hl
    norm_num [radius] at hl
  have h₁ : s • (-u) ≠ axisPoint r := by
    intro he
    have hle : radius (s • (-u)) ≤ 2*s := by
      rw [radius_smul hs.le, mul_comm 2 s]
      exact mul_le_mul_of_nonneg_left hu.2 hs.le
    rw [he, radius_axis hr] at hle
    exact hb.not_ge hle
  simp only [blowUp, zero_add]
  congr 1
  simpa only [smul_neg, sub_neg_eq_add] using h _ h₀ h₁ i j

theorem sameGerm.second_of_reflect (hr : 0 < r)
    (h : ∀ t > (0:ℝ), ∀ x : Point 2, x ≠ 0 → x ≠ axisPoint t → ∀ i j,
      pairTensor F t i j (axisPoint t - x) = pairTensor F t i j x)
    (hf : sameGerm Q F r 0 0) : sameGerm Q F r (axisPoint r) (axisPoint 1) := by
  intro ε hε
  filter_upwards [hf ε hε, Ioo_mem_nhdsGT (half_pos hr),
    Ioo_mem_nhdsGT (half_pos (one_pos : (0:ℝ) < 1))] with s hs hsr hs₁
  intro u hu i j
  have hu' : -u ∈ unitShell := by
    change radius (-u) ∈ Set.Icc 1 2
    rw [radius_neg]
    exact hu
  have hr' : 2*s < r := by linarith only [hsr.2]
  have h₁ : 2*s < 1 := by linarith only [hs₁.2]
  simp only [weighted, blowUp_reflect (h r hr) hr hsr.1 hr' hu' i j,
    blowUp_reflect (h 1 one_pos) one_pos hs₁.1 h₁ hu' i j]
  exact hs (-u) hu' i j

theorem PairWard.of_swap (regular : ∀ r > (0:ℝ), PairLaw F r)
    (far : ∀ r > (0:ℝ), Small (blowUp (pairTensor F r) 0) atTop)
    (first : ∀ r > (0:ℝ), sameGerm Q F r 0 0)
    (translation : ∀ r > (0:ℝ), ∃ b : ℝ,
      HasDerivAt (fun t => line Q (r * Real.exp t)) b 0 ∧
      Tendsto (shiftWork F r) (𝓝[>] 0) (𝓝 b))
    (swap : ∀ r > (0:ℝ), PairSwap F r) : PairWard Q F :=
  ⟨regular, far, first, fun r hr => sameGerm.second_of_reflect hr
    (fun t ht _ hx hp => (regular t ht).reflect (swap t ht) hx hp) (first r hr), translation⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
