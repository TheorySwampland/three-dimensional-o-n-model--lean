module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom

/-! # A uniform number of layers before taking the fine mesh limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter
open Critical Scaling NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

open Current.Lattice.Layer (load expField)
open Strong.Mesh (field)
open Cell (information)

variable {f k : SpinTest 2} {ε : ℝ}

theorem parameters {L : ℝ} (hL : 0 < L) (A C : ℝ) (he : 0 < ε) :
    ∃ (t : ℝ) (N : ℕ), 0 < t ∧
      t * L + 1/t * L * ((999/1000:ℝ)^N * C + 12 * A^2 * (999/1000:ℝ)^N) < ε := by
  let t := (ε/2)/L
  have hp : 0 < t := div_pos (half_pos he) hL
  have ht : t * L < ε := (div_mul_cancel₀ _ hL.ne').trans_lt (half_lt_self he)
  have hn := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 999/1000) (by norm_num)
  have h := ((((hn.mul_const C).add (hn.const_mul (12 * A^2))).const_mul
    (1/t * L)).const_add (t * L))
  rw [zero_mul,mul_zero,add_zero,mul_zero,add_zero] at h
  obtain ⟨N,hN⟩ := (h.eventually_lt_const ht).exists
  exact ⟨t,N,hp,hN⟩

theorem select (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hf : HasCompactSupport ⇑f) (hk : HasCompactSupport ⇑k) (he : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ M : ℕ in atTop, ∀ᶠ i in atTop, ∀ Y : Shift N → Finset Site,
      Hit Y (M * meshRadius (a i)) (load z (a i) f) (load z (a i) k) →
      (∀ s, ∀ x ∈ Y s, load z (a i) f x = 0) → (∀ s, ∀ x ∈ Y s, load z (a i) k x = 0) →
      ∃ s, error ν.toMeasure (information (Y s : Set Site))
        (fun σ => Real.exp (field S z (a i) σ f)) (fun σ => Real.exp (field S z (a i) σ k)) < ε := by
  obtain ⟨B,R,hB,_,hp,hq⟩ := loaded_pair z hf hk
  obtain ⟨m,hm⟩ := exists_nat_ge (2*R)
  obtain ⟨C,_,hv⟩ := variance_bound hν hS ha h hμ hB R hp hq
  let L := 4 * Real.exp (5184*C)
  let A := 2 * B * (2 * |R| + 1)^3
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨t,N,ht,hN⟩ := parameters hL A C he
  refine ⟨N,?_⟩
  have h₀ : 0 < (999/1000:ℝ)^N := by positivity
  filter_upwards [eventually_ge_atTop (2*m),axial_small hν hS ha h hμ h₀] with M hM hx
  filter_upwards [hv,hx,ha.eventually_le_const zero_lt_one] with i hi hi' hb Y hh hu hw
  obtain ⟨s,hs⟩ := average hν hS hf hk hb hB hm hM (hp _) (hq _) hi hh hu hw ht
  exact ⟨s,hs.trans_lt (lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ 12*A^2)))
      (by positivity : 0 ≤ 1/t * L))) hN)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
end
