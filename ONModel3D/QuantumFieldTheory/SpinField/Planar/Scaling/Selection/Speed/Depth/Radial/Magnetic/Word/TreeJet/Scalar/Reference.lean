module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Visit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Measure the absolute output in the local free cube, with the two predictions at its own wall and at a larger wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Chain.Scale.Report.Gain.Carrier (reader)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m n b : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    (Y : Kernel (↥S → A) I) (P : Sensor A 0 L)
    {r δ η M K : ℝ} {k : ℕ}

namespace Kernel

def shifted (z : Site) (f : I → ℝ) := Y.value P f ∘ StatisticalMechanics.shift (-z)

theorem shifted_bounded (z : Site) (f : I → ℝ) :
    IsBoundedObservable (Y.shifted P z f) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => |f i|)).bddAbove
  have hh : IsBoundedObservable (Y.value P f) :=
    ⟨Y.value_measurable P f,c,Y.value_le P (fun i => hc (Set.mem_range_self i))⟩
  exact hh.translate _

theorem shifted_add (z : Site) (f g : I → ℝ) :
    Y.shifted P z (f+g) = Y.shifted P z f + Y.shifted P z g := by
  funext σ
  simp only [shifted,value,Function.comp_apply,Pi.add_apply,mul_add,sum_add_distrib]

theorem shifted_sub (z : Site) (f g : I → ℝ) :
    Y.shifted P z (f-g) = Y.shifted P z f - Y.shifted P z g := by
  funext σ
  simp only [shifted,value,Function.comp_apply,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem shifted_nonneg (z : Site) {f : I → ℝ} (h : ∀ i, 0 ≤ f i) (σ : Ω) :
    0 ≤ Y.shifted P z f σ :=
  sum_nonneg fun i _ => mul_nonneg (Y.obs_nonneg ..) (h i)

theorem shifted_abs (z : Site) (f : I → ℝ) (σ : Ω) :
    |Y.shifted P z f σ| ≤ Y.shifted P z (fun i => |f i|) σ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_congr rfl fun i _ => by
    rw [abs_mul,abs_of_nonneg (Y.obs_nonneg ..)]).le

theorem shifted_price (z : Site) (f g : I → ℝ) (n : ℕ) :
    prediction (Y.shifted P z f) n ≤ prediction (Y.shifted P z g) n +
      prediction (Y.shifted P z (f-g)) n := by
  have hi := prediction_add_le (Y.shifted_bounded P z g) (Y.shifted_bounded P z (f-g)) n
  rwa [← shifted_add,add_comm g,sub_add_cancel] at hi

end Kernel

namespace Kernel

def massAt (z : Site) (m : ℕ) (i : I) :=
  ∫ σ, Y.obs P i (StatisticalMechanics.shift (-z) σ) ∂(freeCube m).toMeasure

theorem mass_sum (z : Site) (m : ℕ) : ∑ i, Y.massAt P z m i = 1 := by
  have hi (i : I) (_ : i ∈ univ) : Integrable
      (fun σ => Y.obs P i (StatisticalMechanics.shift (-z) σ)) (freeCube m).toMeasure := by
    have hb : IsBoundedObservable (Y.obs P i) :=
      ⟨(Y.obs_test P i).1,1,(Y.obs_test P i).2⟩
    exact (hb.translate _).integrable _
  simp only [massAt]
  rw [← integral_finsetSum _ hi]
  simp only [Y.obs_total,integral_const,probReal_univ,one_smul]

def reference (z : Site) (m b : ℕ) : Scalar.Charge I where
  μ := Y.massAt P z m
  positive _ := integral_nonneg fun _ => Y.obs_nonneg ..
  total := Y.mass_sum P z m
  inner f := prediction (Y.shifted P z f) m
  outer f := prediction (Y.shifted P z f) b
  inner_pos _ := prediction_nonneg _ _
  outer_pos _ := prediction_nonneg _ _
  inner_sub f g := Y.shifted_price P z f g m
  outer_sub f g := Y.shifted_price P z f g b

theorem reference_mean (z : Site) (m b : ℕ) (f : I → ℝ) :
    (Y.reference P z m b).mean f =
      ∫ σ, Y.shifted P z f σ ∂(freeCube m).toMeasure := by
  have hi (i : I) (_ : i ∈ univ) : Integrable
      (fun σ => Y.obs P i (StatisticalMechanics.shift (-z) σ) * f i) (freeCube m).toMeasure := by
    have hb : IsBoundedObservable (Y.obs P i) :=
      ⟨(Y.obs_test P i).1,1,(Y.obs_test P i).2⟩
    exact ((hb.translate _).integrable _).mul_const _
  simp only [Scalar.Charge.mean,reference,massAt,shifted,Function.comp_apply,value]
  rw [integral_finsetSum _ hi]
  simp only [integral_mul_const]

theorem reference_pos (z : Site) (hm : 0 < m) (b : ℕ) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (Y.reference P z m b).mean f = prediction (Y.shifted P z f) m := by
  have hh := Y.shifted_bounded P z f
  rw [reference_mean,prediction_eq_integral hh.1,← wall_integral hm (hh.integrable _)]
  exact integral_congr_ae (.of_forall fun _ => (abs_of_nonneg
    (integral_nonneg (Y.shifted_nonneg P z hf))).symm)

end Kernel

def Forward (ν : ProbabilityMeasure Ω) (M : ℝ) :=
  1 ≤ M ∧ ∀ r : ℕ, 0 < r → ∀ f : Observable, IsBoundedObservable f →
    DependsOn f (box r : Set Site) →
    (∫ σ, |f σ| ∂ν.toMeasure) ≤ M * (∫ σ, |f σ| ∂(freeCube r).toMeasure) ∧
    ∀ n, r ≤ n → (∫ σ, |f σ| ∂(freeCube n).toMeasure) ≤
      M * (∫ σ, |f σ| ∂(freeCube r).toMeasure)

theorem make_forward (hν : IsFreeBoundaryState betaChi ν) : ∃ M, Forward ν M := by
  obtain ⟨C,_,h⟩ := Transfer.forward hν
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro r hr f hf he
  have hm := mul_le_mul_of_nonneg_right (le_max_right 1 C)
    (integral_nonneg (μ := (freeCube r).toMeasure) (fun σ => abs_nonneg (f σ)))
  exact ⟨(h r hr f hf he).1.trans hm,fun n hn => ((h r hr f hf he).2 n hn).trans hm⟩

namespace Kernel

def Housed (z : Site) (m : ℕ) :=
  ∀ f : I → ℝ, DependsOn (Y.shifted P z f) (box m : Set Site)

theorem dominates (z : Site) (hm : 0 < m) (hb : m ≤ b) (h : Forward ν M)
    (hu : Y.Housed P z m) : (Y.reference P z m b).Domination M := by
  intro f
  have hf := Y.shifted_bounded P z f
  have hi : (∫ σ, |Y.shifted P z f σ| ∂(freeCube m).toMeasure) ≤
      (Y.reference P z m b).absMean f := by
    rw [Scalar.Charge.absMean,reference_mean]
    exact integral_mono (hf.integrable _).abs ((Y.shifted_bounded P z _).integrable _)
      (Y.shifted_abs P z f)
  exact ⟨(prediction_le_integral hm hf.1 (hf.integrable _)).trans
    (hi.trans (le_mul_of_one_le_left (Scalar.Charge.absMean_pos ..) h.1)),
    (prediction_le_integral (hm.trans_le hb) hf.1 (hf.integrable _)).trans
      (((h.2 m hm _ hf (hu f)).2 b hb).trans
        (mul_le_mul_of_nonneg_left hi (zero_le_one.trans h.1)))⟩

end Kernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
