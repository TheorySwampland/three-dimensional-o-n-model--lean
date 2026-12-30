module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Correct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same corrected single-region reading represents the two
ordinary mutual informations: one between disjoint regions, one
between a core and the exterior of its hull. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity

open Filter UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x Ω : H} {ι : Type*} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {U A B S : Finset ι} {f : Finset ι → ℝ}

open Refined.Valuation Finset

variable {p : Grid ι}

structure RingDomain (M : Finset ι → VonNeumannAlgebra H) (x : H) (U A : Finset ι) : Prop where
  chart : FiniteInfo x (outside M) (M (U ∪ A))
  hull : FiniteInfo x (M A) (M (U ∪ A)).commutant

namespace Bounded

variable (m : Bounded M Ω)
include m

theorem empty_info (hx : ‖x‖ = 1) (hf : FiniteInfo x (outside M) (M S)) :
    outerInfo M x ∅ = 0 := by
  have he := hf.mono hx le_rfl (m.mono (empty_subset _))
  rw [outerInfo,mutual_swap hx (m.apart ∅)]
  exact empty_information hx (m.matrix ∅) (m.local_comm (disjoint_empty_left _))
    (m.apart ∅).symm (he.swap hx (m.apart ∅))

theorem ordinary_info (hx : ‖x‖ = 1) (ha : Disjoint A B) (hf : FiniteInfo x (M A) (M B)) :
    (observed M x ∅ A B).toReal = mutualInfo x (M A) (M B) := by
  rw [m.measured]
  exact ordinary hx (m.triple (disjoint_empty_left _) (disjoint_empty_left _) ha)
    (m.local_comm (disjoint_empty_left _)) (m.mono (empty_subset _)) hf

theorem single_pair (hx : ‖x‖ = 1) (ha : Disjoint A B)
    (hf : FiniteInfo x (M A) (M B)) (hg : FiniteInfo Ω (M A) (M B))
    (hu : FiniteInfo x (outside M) (M S)) (hv : FiniteInfo Ω (outside M) (M S))
    (hc : Represents M x Ω (single M x Ω p f) ∅ A B) :
    let t := single M x Ω p f
    t A + t B - t (A ∪ B) = Form.joint (M A) (M B) x Ω - mutualInfo Ω (M A) (M B) := by
  have he : (outerInfo M x - outerInfo M Ω) ∅ = 0 := by
    rw [Pi.sub_apply,m.empty_info hx hu,m.empty_info m.vacuum.unit hv,sub_zero]
  have ht : single M x Ω p f ∅ = cost M x Ω ∅ := corrected_empty he
  rw [Represents,changeAt,m.ordinary_info hx ha hf,m.ordinary_info m.vacuum.unit ha hg] at hc
  simp only [four,empty_union,ht,cost] at hc
  dsimp only
  rw [Form.joint,Read.Mix.value,Read.Mix.direction_unit hx,hx,one_pow,one_mul,← m.union]
  linarith only [hc]

variable [TopologicalSpace.SeparableSpace H]

theorem single_ring (hx : ‖x‖ = 1) (hu : Disjoint U A)
    (h : Exact M U) (ha : Exact M A) (hv : Exact M (U ∪ A))
    (hw : Exact M Uᶜ) (hy : Exact M (U ∪ A)ᶜ)
    (ht : truncateRail (M (U ∪ A)) (M A) = M U)
    (hf : RingDomain M x U A) (hg : RingDomain M Ω U A)
    (hs : ∀ i ∈ A, ∀ j ∈ (U ∪ A)ᶜ, p.separated i j)
    (hc : Represents M x Ω f U A (U ∪ A)ᶜ) (hd : Represents M x Ω f ∅ A (U ∪ A)ᶜ) :
    let t := single M x Ω p f
    t A + t (U ∪ A) - t U = Form.exterior (M A) (M (U ∪ A)) x Ω -
      mutualInfo Ω (M A) (M (U ∪ A)).commutant := by
  have hX := m.outer_shell hx hu h ha hv hw hy hf.chart hf.hull
  have hY := m.outer_shell m.vacuum.unit hu h ha hv hw hy hg.chart hg.hull
  let j := mutualInfo x (M A) (M (U ∪ A)).commutant - mutualInfo Ω (M A) (M (U ∪ A)).commutant
  have he : 2 * j = four (p.energy f - cost M x Ω) U A (U ∪ A)ᶜ +
      four (p.energy f - cost M x Ω) ∅ A (U ∪ A)ᶜ +
      (outerInfo M x - outerInfo M Ω) A + (outerInfo M x - outerInfo M Ω) (U ∪ A) -
      (outerInfo M x - outerInfo M Ω) U := by
    rw [hc.project hs,hd.project hs,changeAt,changeAt]
    simp only [j,Pi.sub_apply]
    linarith only [hX,hY]
  dsimp only
  rw [single,shell_corrected hu he,Form.exterior,Read.Mix.value,
    Read.Mix.direction_unit hx,hx,one_pow,one_mul,ht]
  unfold cost j
  ring

end Bounded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity
