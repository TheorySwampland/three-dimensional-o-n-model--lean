module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Probe

/-! Translation flux of the stress at a separated collection of
magnetic points. For a compact cutoff disjoint from all points the
local charge vanishes exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space magnify)
open Insertion.Radial.Mirror (WeakDivergence)
open WardFlux.Single (localAction LocalLaw Killing localCharge current)
open WardFlux (jac entry)

variable {K : Kernel 2} {μ : FieldLaw 2} {Δ B : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem stressEntry_symmetric (K : Kernel 2) (Δ B : ℝ) (i j : Fin 3) :
    stressEntry K Δ B i j = stressEntry K Δ B j i := by
  simp only [stressEntry, Splitting.symmetricPart, Matrix.transpose_single, add_comm]

theorem stressEntry_mode (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (i j : Fin 3) :
    Mode (magneticExtension K) Δ 3 (stressEntry K Δ B i j) :=
  stress_mode hν hS h _ _

theorem stress_weak (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hl : LocalLaw (Shear.Single.ordered K Δ B) K Δ) :
    WeakDivergence (magneticExtension K) Δ (stressEntry K Δ B) := by
  intro n l y hy g hg q hq hd b
  have hk : Killing (fun _ => axis (d := 2) b) := by
    intro x
    refine ⟨0, fun a k => ?_⟩
    simp [jac]
  have ht (i : Fin n) : g =ᶠ[𝓝 (y i)] (fun _ => 0) := by
    have hn : y i ∉ tsupport ⇑g := by
      intro hi
      have hfar := hd (y i) hi i
      norm_num [magnify, radius] at hfar
    filter_upwards [(isClosed_tsupport ⇑g).isOpen_compl.mem_nhds hn] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have he := hl l (g := ⇑g) (c := fun _ => 0) hy contDiff_const hk (g.smooth _) hg ht
  simp only [zero_mul, Finset.sum_const_zero] at he
  unfold localCharge current at he
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) he
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : (∑ k, entry (Shear.Single.ordered K Δ B) l y a k x *
      (axis (d := 2) b) k) = entry (Shear.Single.ordered K Δ B) l y a b x := by
    simp [axis, Pi.single_apply]
  dsimp only
  rw [ha, show fderiv ℝ g x (axis a) = wardPartial ℝ a g x from (wardPartial_apply a g x).symm]
  by_cases hz : wardPartial ℝ a g x = 0
  · rw [hz, mul_zero, mul_zero]
  have hx := partial_support g a (subset_tsupport _ (Function.mem_support.mpr hz))
  rw [measure_stressEntry hν hS h hq B l hy (hd x hx)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
