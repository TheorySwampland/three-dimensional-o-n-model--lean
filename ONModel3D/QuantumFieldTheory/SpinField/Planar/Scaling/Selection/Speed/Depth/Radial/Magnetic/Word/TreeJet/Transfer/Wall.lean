module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Reverse

/-! Optimize the wall sign separately on each visible report and then sum the costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer

open Critical Filter MeasureTheory ProbabilityTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band (domain)
open Recovery.Layer.Band.Tree (coins coins_mass)
open Stress.Fixed.Gap.Report (Test)
open scoped Topology Classical ProbabilityTheory

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {o : Site} {L m n : ℕ} {Q : Sensor A 0 L} {ν : ProbabilityMeasure Ω}


open Recovery.Layer.Band.Tree (outer panel extra glue extract extract_glue extra_glue glue_extract)
open UniqueCFT.Report (Law)
open Finset

open Block (region)
variable {I : Type} [Fintype I] (e : I ≃ (↥(outer m n) → A)) {r : ℕ}
    {X : I → Observable} {d : ℝ}

def residual (Q : Sensor A 0 L) (o : Site) (X : I → Observable) (i : I) : Observable :=
  fun σ => placed e Q o i σ * X i σ

structure Interior (ν : ProbabilityMeasure Ω) (Q : Sensor A 0 L) (o : Site)
    (X : I → Observable) (r : ℕ) : Prop where
  positive : 0 < r
  support : region o L (box n) ⊆ box (r-1)
  near : ∀ i, DependsOn (X i) (region o L (box m) : Set Site)
  test : ∀ i, Test (X i) 2
  centered : ∀ i, (∫ σ, residual e Q o X i σ ∂ν.toMeasure) = 0

variable {e}
omit [Fintype I] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Interior.locality (h : Interior e ν Q o X r) (hmn : m ≤ n) (i : I) :
    DependsOn (residual e Q o X i) (box r : Set Site) := by
  have hh : region o L (box n) ⊆ box r := h.support.trans (Cut.box_subset (Nat.sub_le r 1))
  intro σ τ hστ
  exact congrArg₂ (· * ·)
    ((placed_support e Q o i).mono (coe_subset.mpr hh) hστ)
    ((h.near i).mono (coe_subset.mpr ((Block.region_mono (Cut.box_subset hmn)).trans hh)) hστ)

omit [Fintype I] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Interior.measurable (h : Interior e ν Q o X r) (i : I) :
    Measurable (residual e Q o X i) :=
  (placed_measurable e Q o i).mul (h.test i).1

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Interior.wall (h : Interior e ν Q o X r) (hmn : m ≤ n) (hν : IsFreeBoundaryState betaChi ν)
    (ha : Estimate ν (likelihood Q m n) (region 0 L (box m)) (region 0 L (domain n)) d) :
    ∑ i, wallReading ν (residual e Q o X i) r ≤ d := by
  have hh (i : I) := (preservesWall_state hν r).test h.positive (h.measurable i)
    ((bounded _ h.measurable (placed_bound e Q o h.test) i).integrable ν) (h.locality hmn i)
  choose Z hz hw using hh
  have hx (i : I) : DependsOn (Z i) (region o L (domain n) : Set Site)ᶜ := by
    refine (hz i).support.mono ?_
    exact fun _ hi he => (mem_sdiff.mp hi).2 (h.support
      (Block.region_mono (Cut.box_subset (Nat.sub_le n 4)) he))
  simp_rw [hw]
  exact (le_abs_self _).trans (ha.shift e hν o X Z h.test
    (fun i => ⟨(hz i).measurable,(hz i).unit⟩) h.near hx h.centered)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer
end
