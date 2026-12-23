module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Lower
public import Mathlib.Data.List.Permutation

/-! The clock centred at the terminal vertex converges once the joint readings of fixed windows do. The number of frozen marks is fixed before the lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory Filter
open Kernel (Green)
open State (Arrival Window smear chain plateau)
open Long.Cone.Flow (reading ordered Ended Carried)
open Height.Wave (Space)
open Threshold
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ → ℕ} {𝒰 : Filter ℕ}
  {S : ℕ → Arrival} {U f w φ : Space → ℝ} {K : Space → ℝ≥0∞} {h : Measure Space} {M n : ℕ}

theorem replicate_sum (F : List (Space → ℝ) → ℝ) (φ : Space → ℝ) (j : ℕ) :
    ((List.replicate j φ).permutations.map F).sum = (j.factorial:ℝ) * F (List.replicate j φ) := by
  have he : (List.replicate j φ).permutations.map F =
      List.replicate (List.replicate j φ).permutations.length (F (List.replicate j φ)) := by
    refine List.eq_replicate_iff.mpr ⟨List.length_map _,fun x hx => ?_⟩
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    rw [List.perm_replicate.mp (List.mem_permutations.mp hm)]
  rw [he,List.sum_replicate,List.length_permutations,List.length_replicate,nsmul_eq_mul]

/-- The joint readings of windows in the inner ball, with one measure for the first mark. -/
def Carries (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (𝒰 : Filter ℕ)
    (S : ℕ → Arrival) (U : Space → ℝ) (h : Measure Space) : Prop :=
  IsFiniteMeasure h ∧ ∀ (l : List (Space → ℝ)) (f : Space → ℝ), l ≠ [] →
    (∀ φ ∈ l, Window φ 7) → Window f 7 →
      Tendsto (fun i => reading (S i) ν (v i) l f) 𝒰
        (𝓝 (l.permutations.map fun m => ordered U h m f).sum)

theorem edge (hφ : Window φ 7) {x : Space} (hx : x ∉ Metric.ball (0:Space) 7) : φ x = 0 := by
  have hn : 7 ≤ ‖x‖ := by simpa using hx
  have ht : Tendsto (fun n : ℕ => φ ((1+1/((n:ℝ)+1)) • x)) atTop (𝓝 (φ x)) := by
    have hs : Tendsto (fun n : ℕ => (1+1/((n:ℝ)+1)) • x) atTop (𝓝 ((1+0:ℝ) • x)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1).smul_const x
    rw [add_zero,one_smul] at hs
    exact (hφ.continuous.tendsto x).comp hs
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (hφ.outside _ ?_).symm)
  have hp : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- Only the part of the first measure in the inner ball is read by inner windows. -/
theorem carries_of_ball {k : Measure Space} [IsFiniteMeasure h] (hc : Carried ν v 𝒰 S U k)
    (he : k.restrict (Metric.ball 0 7) = h.restrict (Metric.ball 0 7)) : Carries ν v 𝒰 S U h := by
  refine ⟨inferInstance,fun l f hl hw hf => ?_⟩
  have ht := hc.2 l f hl (fun φ hφ => (hw φ hφ).mono (by norm_num)) (hf.mono (by norm_num))
  have hs : (l.permutations.map fun m => ordered U k m f) =
      l.permutations.map fun m => ordered U h m f := by
    refine List.map_congr_left fun m hm => ?_
    have hp := List.mem_permutations.mp hm
    cases m with
    | nil => exact (hl hp.symm.eq_nil).elim
    | cons φ m =>
      have hφ := hw φ (hp.subset List.mem_cons_self)
      have hz (μ : Measure Space) : (∫ x, φ x * Flow.tail U m f x ∂μ) =
          ∫ x in Metric.ball 0 7, φ x * Flow.tail U m f x ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [edge hφ hx,zero_mul]).symm
      rw [ordered,ordered,hz k,hz h,he]
  rwa [hs] at ht

theorem Carries.equal (hc : Carries ν v 𝒰 S U h) (hφ : Window φ 7) (hf : Window f 7) (n : ℕ) :
    Tendsto (fun i => reading (S i) ν (v i) (List.replicate (n+1) φ) f) 𝒰
      (𝓝 (((n+1).factorial:ℝ) * ordered U h (List.replicate (n+1) φ) f)) := by
  have ht := hc.2 (List.replicate (n+1) φ) f (by simp)
    (fun ψ hψ => by rwa [List.eq_of_mem_replicate hψ]) hf
  rwa [replicate_sum] at ht

/-- The conclusion for single states with the same measure at the first mark and at the end. -/
theorem moments (hU : Dress U K) (hν : IsFreeBoundaryState betaChi ν) (hM : 7 ≤ M)
    (hS : ∀ i, (S i).Ready M (v i)) (he : Ended ν v 𝒰 S h) (hc : Carries ν v 𝒰 S U h)
    (hf : Window f 5) (hw : Window w 2) (j : ℕ) :
    Tendsto (fun i => (S i).moment ν (v i) f w j) 𝒰 (𝓝 (chain U w (smear f h) j)) := by
  have hh := hc.1
  have hf' : Window f 7 := hf.mono (by norm_num)
  cases j with
  | zero =>
    have h₀ : chain U w (smear f h) 0 = ∫ x, f x ∂h := by simp [chain,smear]
    rw [h₀]
    refine (he.2 f (hf'.mono (by norm_num))).congr fun i => ?_
    simp only [reading,Flow.clocks,List.map_nil,List.prod_nil,Arrival.moment,pow_zero]
  | succ n =>
    obtain ⟨g,hg,hcell⟩ := exists_cells hf hw n
    have hP : Window (plateau 6) 7 := (State.plateau_window 6).mono (by norm_num)
    obtain ⟨_,_,h₁⟩ := hcell 1 one_pos
    have hN := h₁.major
    let B := ordered U h (List.replicate (n+1) (bound g w)) (plateau 6)
    let Q := ((n+1).factorial:ℝ) * B
    have hB : 0 ≤ B := hU.ordered_nonneg hN hP n
    have hQ : 0 ≤ Q := by positivity
    let C := (n+1) * (Q+1) + ((n+1).factorial:ℝ) * (3^(n+1) * B)
    have hC : 0 ≤ C := by positivity
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let κ := min 1 (ε/(2*(C+1)))
    have hκ : 0 < κ := lt_min one_pos (by positivity)
    have hκC : κ * C < ε/2 := by
      have hk : κ * C ≤ ε/(2*(C+1)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC
      refine hk.trans_lt ?_
      rw [div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    obtain ⟨T,χ,hcut⟩ := hcell κ hκ
    have ht := tendsto_finsetSum T fun c hT =>
      Carries.equal hc (hcut.mark c hT) (hcut.part c hT) n
    have hr := Carries.equal hc hN hP n
    filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε),
      hr.eventually_lt_const (show ((n+1).factorial:ℝ) * B < Q+1 from lt_add_one _)] with i hi₁ hi₂
    have hm := hcut.moment hw (hS i) hν hM hκ.le
    have hl := hcut.compare (h := h) hU hg hf hw hκ.le (min_le_left _ _)
    rw [Real.dist_eq,← Finset.mul_sum] at hi₁
    rw [Real.dist_eq,chain]
    have hq : κ * (n+1) * reading (S i) ν (v i) (List.replicate (n+1) (bound g w)) (plateau 6) ≤
        κ * ((n+1) * (Q+1)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi₂.le (by positivity)) hκ.le
    have hl' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (n+1).factorial)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n+1).factorial),← abs_mul,mul_sub,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n+1).factorial)] at hl'
    have hκC' : κ * ((n+1) * (Q+1)) + ((n+1).factorial:ℝ) * (κ * 3^(n+1) * B) = κ * C := by
      simp only [C]; ring
    rw [abs_lt] at hi₁ ⊢
    rw [abs_le] at hm hl'
    constructor <;> linarith [hm.1,hm.2,hl'.1,hl'.2,hi₁.1,hi₁.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
