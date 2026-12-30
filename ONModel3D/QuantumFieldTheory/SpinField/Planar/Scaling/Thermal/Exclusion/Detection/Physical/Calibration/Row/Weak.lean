module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Row.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Row.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Conditional
import Mathlib.Tactic.Choose

/-! On every row where the controlled window fits, the full
physical reset is the weak limit of nonnegative unit columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Sample

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Critical (Spacing)
open Thermal.Exclusion.Detection.Positive (prior square)
open Positive.Disk (Exterior attach)
open Positive.Disk.Split (Mask Column actual)
open Positive.Cross.Plane (State)
open Equator.Plane (Bit block block_mono mem_block layer place)
open Equator.Plane.Bridge (area Row Config)
open Equator.Loop.Time.Light
open Planar.Recovery.Plane.Arm.Law (bits)
open Planar.Recovery.Plane.Arm.Product.Reset (reset reset_norm)
open Planar.Recovery.Plane.Contact (planePosition)
open Planar.Recovery.Plane.Hole.Project (entries Normalized)
open UniqueCFT.Entropy
open Angle (Within exchange flag)
open scoped Classical InnerProductSpace Topology Matrix.Norms.L2Operator

variable {h i : ℕ} {s : Finset Bit} {t : ℕ → ℝ} {a : ℕ → Spacing} {X Z : Set ℂ}

open Positive.Disk.Gibbs (column nonneg)
open Positive.Disk.Split (norm_actual)

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hh : 1 ≤ h) (he : ∀ j, (a j).val = (Real.exp (t j))⁻¹)
    (hf : Fits a X i h) (hg : Fits a Z i h) (hd : Disjoint X Z)

include hW he hf hg in
theorem weak_column :
    ∃ c : ℕ × ℕ → Column (Scale.shell t X i h), (∀ q, (c q).Nonneg) ∧
      ∀ v w : State, Tendsto (fun q => ⟪v,actual hh (c q).project w⟫_ℝ) W
        (𝓝 ⟪v,reduction hν W (reset a X Z hd) i w⟫_ℝ) := by
  let A := reset a X Z hd
  let S := Scale.shell t X i h
  let D (q : ℕ × ℕ) := block q.2 (window h)
  have hn (q : ℕ × ℕ) :
      ∃ M : Matrix (Row (D q)) (Row (D q)) ℂ, ∃ c : Column S,
        ‖M‖ ≤ 1 ∧ c.Nonneg ∧ (window h ⊆ layer q.1 →
        Edge.Coarse.act _ M (i,q) = A.val (i,q) ∧
        ∀ U : Exterior h, ∀ r : Finset Bit, ∀ hr : Within h r, r ⊆ D q →
          ∀ x : Row r, actual hh c.project (attach U (flag hr x)) =
            realPlane hν (Edge.digit hν _ M) (attach U (flag hr x))) := by
    by_cases hq : window h ⊆ layer q.1
    · obtain ⟨M,c,hM,hc,h'⟩ := finite_column hν hh he hf hg hd hq
      exact ⟨M,c,hM,hc,fun _ => h'⟩
    exact ⟨0,column S,by simp,nonneg S,fun h' => (hq h').elim⟩
  choose M c hM hc hm using hn
  have hfit : ∀ᶠ q : ℕ × ℕ in W, window h ⊆ layer q.1 := by
    apply Eventually.filter_mono hW
    exact eventually_curry_iff.mpr ((Equator.Plane.Limit.eventually_layer _).mono
      fun _ h' => .of_forall fun _ => h')
  have hlim := Digit.weak_full hν hW i A (reset_norm a X Z hd) M hM
    (hfit.mono fun q hq => (hm q hq).1)
  let T (q : ℕ × ℕ) := realPlane hν (Edge.digit hν _ (M q))
  let L (q : ℕ × ℕ) := actual hh (c q).project - T q
  have hL (q) : ‖L q‖ ≤ 2 := by
    refine (norm_sub_le ..).trans ?_
    exact (add_le_add (norm_actual hh _)
      ((realPlane_norm hν _).trans ((Edge.digit_bound hν _ (M q)).trans (hM q)))).trans_eq
        one_add_one_eq_two
  have h₀ (v : State) : Tendsto (fun q => L q v) W (𝓝 0) := by
    refine strong_zero hh L hL ?_ v
    intro U s hs x
    filter_upwards [hfit,(Edge.digits_row hW).eventually (Edge.avoid s)] with q hq hd'
    exact sub_eq_zero.mpr ((hm q hq).2 U s hs (window_covers hs hd') x)
  refine ⟨c,hc,fun v w => ?_⟩
  have hz := (tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) (h₀ w)
  rw [inner_zero_right] at hz
  have hr : Tendsto (fun q => ⟪v,T q w⟫_ℝ) W (𝓝 ⟪v,reduction hν W A i w⟫_ℝ) := by
    simp only [T,reduction,realPlane_inner]
    exact (Complex.continuous_re.tendsto _).comp (hlim _ _)
  have hu := hz.add hr
  rw [zero_add] at hu
  refine hu.congr fun q => ?_
  rw [← inner_add_right]
  exact congrArg (inner ℝ v) (sub_add_cancel _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Sample
end
