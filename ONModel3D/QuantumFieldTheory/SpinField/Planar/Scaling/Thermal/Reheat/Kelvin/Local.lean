module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Ratio
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Continue.Analytic

/-! Analytic continuation of a local two-way inversion test.
The point samples and the two orientations can be realized on
different rows. The test does not use a candidate dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Reheat.Reconstruction (favorable inverted)
open Equator.Rigid.Reflect (Local analytic_channel)
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions positions_twice)
open Stress.Fusion.Charge (signs)
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {m : ℕ} {X : Config 2 (m+m)}

def Test (S : LatticeFamily) (P : FieldLaw 2) (X : Config 2 (m+m)) : Prop :=
  ∀ ε > (0:ℝ), ∃ (b : ℕ → Band) (a z : ℕ → Spacing),
    Realization S b a z P ∧ ∃ᶠ j in atTop, favorable X ε (b j) (a j)

def Trial (S : LatticeFamily) (P : FieldLaw 2) (m : ℕ) : Prop :=
  ∃ W : Set (Config 2 (m+m)), Sparse.Patch W ∧
    ∀ X ∈ W, Away X ∧ Test S P X ∧ Test S P (positions X)

def Inverts (P : FieldLaw 2) (m : ℕ) : Prop :=
  ∀ X : Config 2 (m+m), Function.Injective X → Away X → ratio P (positions X) = ratio P X

theorem Test.bound (h : Test S P X) (hS : IsRawField S)
    (hp : ∀ r > (0:ℝ), 0 < profile P r) (hi : Function.Injective X) :
    ratio P X ≤ ratio P (positions X) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_,_,_,hr,hf⟩ := h ε hε
  exact le_of_tendsto_of_tendsto_of_frequently (ratio_limit hr hS hp hi)
    ((ratio_limit hr hS hp (inverted hi)).add_const ε) hf

theorem analytic_product (hS : IsRawField S) (hP : P ∈ family S) (hi : Function.Injective X) :
    AnalyticAt ℝ (product P) X := by
  obtain ⟨_,_,_,_,ha⟩ := Sparse.reconstructs hS hP
  unfold product
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  let f := fun Y : Config 2 (m+m) =>
    (![Y (i.castAdd m),Y (i.natAdd m)] : Config 2 2)
  have hf : AnalyticAt ℝ f X := by
    apply AnalyticAt.pi
    intro j
    fin_cases j
    · exact (ContinuousLinearMap.proj (i.castAdd m) : Config 2 (m+m) →L[ℝ] Point 2).analyticAt X
    exact (ContinuousLinearMap.proj (i.natAdd m) : Config 2 (m+m) →L[ℝ] Point 2).analyticAt X
  have hj : Function.Injective (f X) := Matrix.injective_pair_iff_ne.mpr (different hi i)
  exact (analyticAt_const (v := (2:ℝ))).mul ((ha 2 ![0,0] _ hj).comp (f := f) hf)

theorem analytic_ratio (hS : IsRawField S) (hP : P ∈ family S)
    (hp : ∀ r > (0:ℝ), 0 < profile P r) (hi : Function.Injective X) :
    AnalyticAt ℝ (ratio P) X := by
  obtain ⟨_,_,_,_,ha⟩ := Sparse.reconstructs hS hP
  exact (analytic_channel ha (signs m m) hi).div (analytic_product hS hP hi)
    (positive hS hP hp hi).ne'

theorem Trial.inverts (h : Trial S P m) (hS : IsRawField S) (hP : P ∈ family S)
    (hp : ∀ r > (0:ℝ), 0 < profile P r) : Inverts P m := by
  obtain ⟨W,⟨hw,_,_,hc⟩,ht⟩ := h
  have ho := UniqueCFT.isOpen_distinct_config (m+m)
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp (mem_of_mem_nhds hc) _ isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hc)
  have hz₀ := (ht z hz').1
  have hl : Local 0 (ratio P (m := m)) := by
    refine ⟨z,hw z hz',hz₀,?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hz,ho.eventually_mem (hw z hz'),Equator.Rigid.Reflect.near hz₀] with y hy hy' hd
    have := mem_closure_iff_nhdsWithin_neBot.mp hy
    have ha := analytic_ratio hS hP hp hy'
    have hb := (analytic_ratio hS hP hp (inverted hy')).comp (FirstZero.Ball.analytic_positions hd)
    simp only [FirstZero.Ball.weight,mul_zero,Real.rpow_zero,Finset.prod_const_one,one_mul]
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[W] y)
      (hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    obtain ⟨_,h₁,h₂⟩ := ht v hv
    have he := h₂.bound hS hp (inverted (hw v hv))
    rw [positions_twice] at he
    exact he.antisymm (h₁.bound hS hp (hw v hv))
  intro y hi hd
  simpa [FirstZero.Ball.weight] using hl.everywhere (fun _ => analytic_ratio hS hP hp) hi hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
end
