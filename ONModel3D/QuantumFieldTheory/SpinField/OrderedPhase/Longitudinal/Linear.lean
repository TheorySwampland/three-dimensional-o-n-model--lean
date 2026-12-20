module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Block

/-! Linear operations on the readings in a translated box sum.
Each translated reading is square-integrable by stationarity, so a
finite family needs no common bound on its localization radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState mem_shift)

variable {N : ℕ+} {ι : Type*} {μ : Measure (SpinConfiguration N)}
  {U W V : SpinConfiguration N → ℝ}

theorem windowSum_add (R : ℕ) (U W : SpinConfiguration N → ℝ) :
    windowSum R (U + W) = windowSum R U + windowSum R W := by
  funext σ
  simp only [windowSum_apply,Pi.add_apply,Finset.sum_add_distrib]

theorem windowSum_sub (R : ℕ) (U W : SpinConfiguration N → ℝ) :
    windowSum R (U - W) = windowSum R U - windowSum R W := by
  funext σ
  simp only [windowSum_apply,Pi.sub_apply,Finset.sum_sub_distrib]

theorem windowSum_smul (R : ℕ) (c : ℝ) (U : SpinConfiguration N → ℝ) :
    windowSum R (c • U) = c • windowSum R U := by
  funext σ
  simp only [windowSum_apply,Pi.smul_apply,Finset.smul_sum]

theorem windowSum_sum (R : ℕ) (s : Finset ι) (F : ι → SpinConfiguration N → ℝ) :
    windowSum R (∑ i ∈ s, F i) = ∑ i ∈ s, windowSum R (F i) := by
  funext σ
  simp only [windowSum_apply,Finset.sum_apply]
  rw [Finset.sum_comm]

theorem windowSum_const (N : ℕ+) (R : ℕ) (c : ℝ) :
    windowSum R (fun _ : SpinConfiguration N => c) = fun _ => ((box R).card : ℝ) * c := by
  funext σ
  rw [windowSum_apply,Finset.sum_const,nsmul_eq_mul]

theorem memLp_windowSum_of_memLp (hr : IsReflectionPositiveState μ) (hU : MemLp U 2 μ)
    (R : ℕ) : MemLp (windowSum R U) 2 μ :=
  memLp_finsetSum' _ fun x _ => mem_shift hr x hU

theorem windowCov_comm (μ : Measure (SpinConfiguration N)) (R : ℕ)
    (U V : SpinConfiguration N → ℝ) : windowCov μ R U V = windowCov μ R V U := by
  unfold windowCov
  rw [covariance_comm]

theorem windowCov_smul_left (μ : Measure (SpinConfiguration N)) (R : ℕ) (c : ℝ)
    (U V : SpinConfiguration N → ℝ) : windowCov μ R (c • U) V = c * windowCov μ R U V := by
  unfold windowCov
  rw [windowSum_smul,covariance_smul_left,mul_div_assoc]

theorem windowCov_const_left (μ : Measure (SpinConfiguration N)) [IsProbabilityMeasure μ]
    (R : ℕ) (c : ℝ) (V : SpinConfiguration N → ℝ) :
    windowCov μ R (fun _ => c) V = 0 := by
  rw [windowCov,windowSum_const,covariance_const_left,zero_div]

theorem ZeroCross.symm (hu : ZeroCross μ U V) : ZeroCross μ V U := by
  unfold ZeroCross
  simp_rw [windowCov_comm μ _ V U]
  exact hu

theorem ZeroCross.smul (hu : ZeroCross μ U V) (c : ℝ) : ZeroCross μ (c • U) V := by
  unfold ZeroCross at hu ⊢
  simpa only [windowCov_smul_left,mul_zero] using hu.const_mul c

theorem ZeroCross.const (μ : Measure (SpinConfiguration N)) [IsProbabilityMeasure μ]
    (c : ℝ) (V : SpinConfiguration N → ℝ) : ZeroCross μ (fun _ => c) V := by
  simp only [ZeroCross,windowCov_const_left]
  exact tendsto_const_nhds

variable [IsFiniteMeasure μ]

theorem windowCov_add_left (hr : IsReflectionPositiveState μ) (hU : MemLp U 2 μ)
    (hW : MemLp W 2 μ) (hV : MemLp V 2 μ) (R : ℕ) :
    windowCov μ R (U + W) V = windowCov μ R U V + windowCov μ R W V := by
  unfold windowCov
  rw [windowSum_add,covariance_add_left (memLp_windowSum_of_memLp hr hU R)
    (memLp_windowSum_of_memLp hr hW R) (memLp_windowSum_of_memLp hr hV R),add_div]

theorem windowCov_sub_left (hr : IsReflectionPositiveState μ) (hU : MemLp U 2 μ)
    (hW : MemLp W 2 μ) (hV : MemLp V 2 μ) (R : ℕ) :
    windowCov μ R (U - W) V = windowCov μ R U V - windowCov μ R W V := by
  unfold windowCov
  rw [windowSum_sub,covariance_sub_left (memLp_windowSum_of_memLp hr hU R)
    (memLp_windowSum_of_memLp hr hW R) (memLp_windowSum_of_memLp hr hV R),sub_div]

theorem windowCov_sum_left (hr : IsReflectionPositiveState μ)
    (s : Finset ι) (F : ι → SpinConfiguration N → ℝ)
    (hF : ∀ i ∈ s, MemLp (F i) 2 μ) (hV : MemLp V 2 μ) (R : ℕ) :
    windowCov μ R (∑ i ∈ s, F i) V = ∑ i ∈ s, windowCov μ R (F i) V := by
  unfold windowCov
  rw [windowSum_sum,covariance_sum_left' (X := fun i => windowSum R (F i))
    (fun i hi => memLp_windowSum_of_memLp hr (hF i hi) R)
    (memLp_windowSum_of_memLp hr hV R),Finset.sum_div]

theorem ZeroCross.add (hu : ZeroCross μ U V) (hw : ZeroCross μ W V)
    (hr : IsReflectionPositiveState μ) (hU : MemLp U 2 μ) (hW : MemLp W 2 μ)
    (hV : MemLp V 2 μ) : ZeroCross μ (U + W) V := by
  unfold ZeroCross at hu hw ⊢
  simpa only [windowCov_add_left hr hU hW hV,add_zero] using hu.add hw

theorem ZeroCross.sub (hu : ZeroCross μ U V) (hw : ZeroCross μ W V)
    (hr : IsReflectionPositiveState μ) (hU : MemLp U 2 μ) (hW : MemLp W 2 μ)
    (hV : MemLp V 2 μ) : ZeroCross μ (U - W) V := by
  unfold ZeroCross at hu hw ⊢
  simpa only [windowCov_sub_left hr hU hW hV,sub_zero] using hu.sub hw

theorem ZeroCross.sum (hr : IsReflectionPositiveState μ)
    (s : Finset ι) (F : ι → SpinConfiguration N → ℝ)
    (hF : ∀ i ∈ s, MemLp (F i) 2 μ) (hV : MemLp V 2 μ)
    (hz : ∀ i ∈ s, ZeroCross μ (F i) V) : ZeroCross μ (∑ i ∈ s, F i) V := by
  unfold ZeroCross at hz ⊢
  simpa only [windowCov_sum_left hr s F hF hV,Finset.sum_const_zero] using tendsto_finsetSum s hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
