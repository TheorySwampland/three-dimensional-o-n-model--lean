module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Vanishing

/-! # Concrete heat decay for bounded-length ratios and finitely many stencils -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

variable {T : ℕ → Stencil} {R : ℕ → ℕ} {W : ℕ → Column} {e : Experiment ν}

theorem entry_vanishes (hν : IsFreeBoundaryState betaChi ν)
    (ha : ∀ i, Approximated ν stride (fun n => weighted (T n) (R n) (stride n) i)) :
    Tendsto (Mirror.reading (mirrors T R ν)) atTop (𝓝 0) :=
  vanishing hν (.of_forall fun _ => weighted_ready _ _ _) (.of_forall fun _ => rfl) ha

theorem bounded_ratio {B : ℝ} (hr : ∀ᶠ n in atTop, (R n:ℝ) ≤ B * (n+1)) :
    ∀ᶠ n in atTop, |(R n:ℝ) / stride n| ≤ |B| * (2 * units) := by
  filter_upwards [hr,stride_tendsto.eventually (eventually_gt_atTop 0)] with n hn hd
  have h : (n:ℝ)+1 ≤ (2 * units:ℝ) * stride n := by exact_mod_cast stride_upper n hd
  rw [abs_of_nonneg (by positivity : 0 ≤ (R n:ℝ) / stride n),div_le_iff₀ (by positivity),
    mul_assoc]
  exact hn.trans (mul_le_mul (le_abs_self _) h (by positivity) (abs_nonneg _))

/-- This covers arbitrary switching among a fixed finite collection
of continuous spin stencils, and rays as long as a fixed multiple
of the observation radius. -/
theorem finite_stencil (hν : IsFreeBoundaryState betaChi ν)
    (S : Finset Stencil) (ht : ∀ᶠ n in atTop, T n ∈ S)
    {B : ℝ} (hr : ∀ᶠ n in atTop, (R n:ℝ) ≤ B * (n+1)) :
    Tendsto (Mirror.reading (mirrors T R ν)) atTop (𝓝 0) := by
  classical
  apply entry_vanishes hν
  intro i ε hε
  refine ⟨S.image (fun Z => entry Z i), |B| * (2 * units) + 1,?_,by positivity,?_⟩
  · intro X hx
    obtain ⟨Z,_,rfl⟩ := Finset.mem_image.mp hx
    exact entry_ready Z i
  filter_upwards [ht,bounded_ratio hr] with n hn hb
  refine ⟨1,fun _ => (R n:ℝ) / stride n,fun _ => 0,fun _ => entry (T n) i,
    fun _ => Finset.mem_image_of_mem _ hn,by simp,?_,?_⟩
  · simpa only [Fin.sum_univ_one] using hb.trans (le_add_of_nonneg_right zero_le_one)
  simpa only [weighted,Pi.smul_apply,combination,Fin.sum_univ_one,QFTInfra.LatticeMaximalCorrelation.shift_zero,sub_self,size_zero] using hε.le

theorem fixed_stencil (hν : IsFreeBoundaryState betaChi ν) (T : Stencil)
    {B : ℝ} (hr : ∀ᶠ n in atTop, (R n:ℝ) ≤ B * (n+1)) :
    Tendsto (Mirror.reading (mirrors (fun _ => T) R ν)) atTop (𝓝 0) := by
  classical
  exact finite_stencil hν {T} (.of_forall fun _ => Finset.mem_singleton_self T) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
