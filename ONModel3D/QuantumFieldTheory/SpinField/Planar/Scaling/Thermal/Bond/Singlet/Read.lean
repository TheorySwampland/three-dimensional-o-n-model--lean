module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet.Pair

/-! A test using only separated four-point readings. At each accuracy
a single inner radius suffices. The two outer positions are fixed and
the unknown overlap is only required to stay positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet

open Critical Critical.Interaction Filter MeasureTheory Crossing Crossing.Mobius
open scoped Topology

def read (K : Kernel 2) (Δ r : ℝ) : ℝ :=
  (pattern (K 4) Δ alternating r + pattern (K 4) Δ reversed r) / 2 - 1

def normalized (K : Kernel 2) (Δ t r : ℝ) :=
  read K Δ (t*r) / Real.sqrt (read K Δ (t^2))

def Test (K : Kernel 2) (Δ k : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t : ℝ, 0 < t ∧ t < ε ∧
    c ≤ normalized K Δ t (1/2) ∧
    |normalized K Δ t (1/4) - normalized K Δ t (1/2) * k| < ε

variable {Q : FieldLaw 2} {μ : Spectrum} {Δ e r t k : ℝ}

theorem read_eq (d : Radial Q Δ μ) (hr : 0 < r) (hr' : r < 1) :
    read d.K Δ r = weight μ r := by
  have hi := interior_real hr hr'
  rw [read,d.resolution.alternate _ hi,d.resolution.reverse _ hi]
  have he : Spectrum.value μ r .singlet = 1 + weight μ r := by
    simp only [Spectrum.value,ite_true,weight,partialWave_real hr]
  linarith only [he]

theorem normalized_eq (d : Radial Q Δ μ) (ht : 0 < t) (ht' : t < 1)
    (hr : 0 < r) (hr' : r ≤ 1) :
    normalized d.K Δ t r = overlap μ t r := by
  rw [normalized,overlap,read_eq d (mul_pos ht hr) ((mul_le_of_le_one_right ht.le hr').trans_lt ht'),
    read_eq d (sq_pos_of_pos ht) (pow_lt_one₀ ht.le ht' (by decide : (2:ℕ) ≠ 0))]

theorem Test.matching (d : Radial Q Δ μ) (h : Test d.K Δ k) : Match μ k := by
  obtain ⟨c,hc,hh⟩ := h
  choose t ht ht' hpos hclose using fun n : ℕ =>
    hh (1/((n:ℝ)+1)) (by positivity)
  have hsmall (n) : t n < 1 :=
    (ht' n).trans_le ((div_le_iff₀ (by positivity : (0:ℝ)<n+1)).mpr (by simp))
  have hzero : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun n => (ht n).le) (fun n => (ht' n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall ht⟩
  have hb (n : ℕ) : overlap μ (t n) (1/2) ∈
      Set.Icc c (Real.sqrt (weight μ ((1/2:ℝ)^2))) := by
    refine ⟨?_,cauchy d (ht n) (hsmall n) (by norm_num) (by norm_num)⟩
    rw [← normalized_eq d (ht n) (hsmall n) (by norm_num : (0:ℝ) < 1/2) (by norm_num)]
    exact hpos n
  obtain ⟨x,hx,v,hv,hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun n =>
    overlap μ (t n) (1/2)) hb
  have hdiff : Tendsto (fun n => dist (overlap μ (t n) (1/2) * k) (overlap μ (t n) (1/4)))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm,Real.dist_eq,
      ← normalized_eq d (ht n) (hsmall n) (by norm_num : (0:ℝ) < 1/4) (by norm_num),
      ← normalized_eq d (ht n) (hsmall n) (by norm_num : (0:ℝ) < 1/2) (by norm_num)]
    exact (hclose n).le
  exact ⟨t ∘ v,x,hzero.comp hv.tendsto_atTop,hc.trans_le hx.1,hlim,
    (hlim.mul_const k).congr_dist (hdiff.comp hv.tendsto_atTop)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet
end
