module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Fill.Version
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Mask
import Mathlib.Tactic.Linarith

/-! Each compact window in a region can be read from any
increasing family of open subsets covering it up to volume zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill

open MeasureTheory Critical NonGaussian Scaling Filter QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {W X : Set (Point 2)} {D : ℕ → Set (Point 2)}

open Strong.Magnetic (Window info info_le info_mono)

theorem reading (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hm : Monotone D) (ho : ∀ n, IsOpen (D n))
    (hv : ∀ᵐ x ∂(volume : Measure (Point 2)), x ∈ W → x ∈ ⋃ n, D n)
    (f : Window W) :
    ∃ G : Field 2 → ℝ, Measurable[⨆ n, info (D n)] G ∧
      (fun ω : Field 2 => ω f.val) =ᵐ[μ.toMeasure] G := by
  obtain ⟨g,hg,hg'⟩ := Block.Union.Boundary.Mask.exhaust (isOpen_iUnion ho) f.val
  have hy (n : ℕ) : Measurable[⨆ n, info (D n)] (fun ω : Field 2 => ω (g n)) := by
    obtain ⟨j,hj⟩ := (hg n).1.isCompact.elim_directed_cover D ho (hg n).2.1 hm.directed_le
    exact (Strong.Magnetic.evaluate (hg n).1 hj).mono (le_iSup (fun i => info (D i)) j) le_rfl
  let E := fun n => f.val - g n
  have hb (n x) : ‖E n x‖ ≤ 3 * ‖f.val x‖ := by
    change ‖f.val x - g n x‖ ≤ _
    exact (norm_sub_le ..).trans (by linarith only [(hg n).2.2 x,norm_nonneg (f.val x)])

  have he : ∀ᵐ x ∂(volume : Measure (Point 2)), ∀ᶠ n in atTop, E n x = 0 := by
    filter_upwards [hv] with x hx
    by_cases hw : x ∈ W
    · filter_upwards [hg' x (hx hw)] with n hn
      exact sub_eq_zero.mpr hn.symm
    have hz : f.val x = 0 := by
      by_contra hn
      exact hw (f.property.2 (subset_tsupport _ hn))
    refine .of_forall fun n => norm_le_zero_iff.mp ?_
    exact (hb n x).trans_eq (by rw [hz,norm_zero,mul_zero])
  obtain ⟨hi,ht⟩ := Block.Union.Boundary.residual hν hS ha h hμ f.property.1 hb he
  exact version hy (by simpa only [E,map_sub] using hi) (by simpa only [E,map_sub] using ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill
end
