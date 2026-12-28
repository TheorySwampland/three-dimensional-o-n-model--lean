module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Punctured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Excision of one point preserves compact smeared moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open scoped ContDiff

def bump (x : Point 2) (j : ℕ) : ContDiffBump x :=
  ⟨1/((j:ℝ)+1), 2/((j:ℝ)+1), by positivity, by gcongr; norm_num⟩

def excise (x : Point 2) (j : ℕ) (f : RealTest) (hf : HasCompactSupport ⇑f) : RealTest :=
  (hf.mul_left (f := fun y => (1:ℝ) - bump x j y)).toSchwartzMap
    ((contDiff_const.sub (bump x j).contDiff).mul (f.smooth _))

theorem excise_support (x : Point 2) (j : ℕ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    tsupport ⇑(excise x j f hf) ⊆ tsupport ⇑f :=
  tsupport_mul_subset_right (f := fun y => 1 - bump x j y) (g := ⇑f)

theorem excise_compact (x : Point 2) (j : ℕ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(excise x j f hf) :=
  hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (excise_support x j f hf)

theorem excise_avoids (x : Point 2) (j : ℕ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    x ∉ tsupport ⇑(excise x j f hf) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [(bump x j).eventuallyEq_one] with y hy
  change (1 - bump x j y) * f y = 0
  rw [show bump x j y = 1 from hy, sub_self, zero_mul]

theorem excise_le (x : Point 2) (j : ℕ) (f : RealTest) (hf : HasCompactSupport ⇑f) (y : Point 2) :
    |excise x j f hf y| ≤ |f y| := by
  change |(1 - bump x j y) * f y| ≤ _
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (bump x j).le_one)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (bump x j).nonneg)

theorem excise_eventually {x y : Point 2} (h : y ≠ x)
    (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∀ᶠ j in atTop, excise x j f hf y = f y := by
  have ht : Tendsto (fun j : ℕ => 2/((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_le_const (dist_pos.mpr h)] with j hj
  change (1 - bump x j y) * f y = f y
  rw [(bump x j).zero_of_le_dist hj, sub_zero, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
