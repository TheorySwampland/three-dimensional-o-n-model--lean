module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Quadrature.Estimate

/-! Pass to the continuum density at moving stress locations and fixed exterior configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Diagonal

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open QFTInfra.Foundation
open Stress (position)
open Design (fraction fraction_pos fraction_le fraction_bound)

variable {S : LatticeFamily} {Q : FieldLaw 2} {m : ℕ} {d : Design}
    {η c C r D : ℝ} {l : Fin m → Fin 2} {q : Sequence S Q}
open Collision (cell rounded)
open Selection.Network.Eliminate.Origin.Cap.Traction (Steady Room)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential pairing velocity)

variable (u : Diagonal q d l r D) {f : Fin m → RealTest} {v : Config 2 m} {P : Potential}

theorem continuum_limit (hF : Motion.Regular (d.limitTensor S Q)) (hf : Steady f v P)
    {x : Point 2} {a : ℕ → Site} (ha : Tendsto (fun k => position (u.spacing k) (a k)) atTop (𝓝 x))
    (y : Config 2 m) :
    Tendsto (fun k => u.continuum hf.compact P k (a k) y) atTop
      (𝓝 (Motion.density (d.limitTensor S Q) l (Selection.Network.Eliminate.Origin.Cap.Traction.current P) y x * ∏ i, f i (y i))) := by
  by_cases hy : ∀ i, y i ∈ tsupport ⇑(f i)
  · have hz : y ∈ Motion.zone (Selection.Network.Eliminate.Origin.Cap.Traction.current P) v := by
      refine ⟨?_,fun k i => (hf.steady k _ (hy k)).mono fun _ he => congrFun he i⟩
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.mp (hf.apart hne) (hy i) (hij.symm ▸ hy j)
    have hv := Selection.Network.Eliminate.Origin.Cap.Traction.current_solenoidal hf.stream
    exact ((Motion.continuous_density hF l hv hz x).tendsto.comp
      ((u.rounded_limit y).prodMk_nhds ha)).mul (window_limit hf.compact u.fine u.positive u.small y)
  push Not at hy
  obtain ⟨i,hy⟩ := hy
  have he := image_eq_zero_of_notMem_tsupport hy
  rw [Finset.prod_eq_zero (Finset.mem_univ i) he,mul_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [window_vanish hf.compact u.fine u.positive u.small hy] with k hk
  rw [continuum,tests,hk,mul_zero]

theorem pointwise (hF : Motion.Regular (d.limitTensor S Q)) (hf : Steady f v P)
    (hr : Room f v P r D) {x : Point 2} {a : ℕ → Site}
    (ha : Tendsto (fun k => position (u.spacing k) (a k)) atTop (𝓝 x)) (y : Config 2 m) :
    Tendsto (fun k => u.integrand hf.compact P k (a k) y) atTop
      (𝓝 (Motion.density (d.limitTensor S Q) l (Selection.Network.Eliminate.Origin.Cap.Traction.current P) y x * ∏ i, f i (y i))) := by
  obtain ⟨C,hc⟩ := u.discrepancy hf.compact hr
  have hlim : Tendsto (fun k => C * tolerance k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto tolerance atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).const_mul C
  have ht : Tendsto (fun k => u.integrand hf.compact P k (a k) y -
      u.continuum hf.compact P k (a k) y) atTop (𝓝 0) :=
    squeeze_zero_norm' (hc.mono fun k hk => hk (a k) y) hlim
  simpa only [zero_add,sub_add_cancel] using ht.add (u.continuum_limit hF hf ha y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Diagonal
end
