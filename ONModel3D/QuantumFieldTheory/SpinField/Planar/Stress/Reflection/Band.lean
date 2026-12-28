module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.VariableRate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Four

/-! Uniform joint disjoint-connection estimates for the punctured lattice law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Construction.WallGate

theorem many_variable {t u L n : ℕ} {δ : ℝ} (ht : 1 ≤ t)
    (hu : t ≤ u) (hu' : u ≤ 4 * t) (hL : 64 * (64 * t) ≤ L) (hn : 4 * L ≤ n)
    (hδ : 0 ≤ δ)
    (hc : Angle.UniformCross (window u L) (firstAt u (64 * t) L) (last u L) δ) :
    Many (punctured t n) (window u L) (64 * t) L (2 * δ) := by
  have ha : box L \ box (64 * t - 1) ⊆ window u L := by
    intro x hx
    obtain ⟨h, h'⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr
      ⟨h, fun hm => h' (Bridge.box_mono (by omega : 4 * u ≤ 64 * t - 1) hm)⟩
  have hd : window u L ⊆ window t n := by
    intro x hx
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨Bridge.box_mono (by omega : L ≤ n) h,
      fun hm => h' (Bridge.box_mono (by omega : 4 * t ≤ 4 * u) hm)⟩
  exact many (by omega) hL Finset.sdiff_subset ha hd hδ hc

theorem many_window {t L : ℕ} {δ : ℝ} (ht : 1 ≤ t) (hL : 64 * (64 * t) ≤ L)
    (hδ : 0 ≤ δ) (hc : Angle.UniformCross (window t L) (first t L) (last t L) δ) :
    Many (punctured t (4 * L)) (window t L) (64 * t) L (2 * δ) :=
  many_variable ht le_rfl (by omega) hL le_rfl hδ hc

theorem jointAll : JointAll := by
  filter_upwards [eventually_ge_atTop 1] with t ht u hu hu' L hL n hn δ hδ hc
  exact (many_variable ht hu hu' hL hn hδ hc).pairEstimate

theorem joint : Joint := jointAll.basic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
