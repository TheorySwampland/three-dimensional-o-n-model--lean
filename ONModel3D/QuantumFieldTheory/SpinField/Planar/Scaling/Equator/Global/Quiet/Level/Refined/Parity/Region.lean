module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Empty
import Mathlib.Tactic.Linarith

/-! Apply the opposite-condition identities on marked subsets of
a bounded chart. The ordinary readings require finiteness only for
the largest separated pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity

open Filter UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x Ω : H} {ι : Type*} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {U A B S : Finset ι} {f : Finset ι → ℝ}

open Refined.Valuation Finset

def outerInfo (M : Finset ι → VonNeumannAlgebra H) (x : H) (S : Finset ι) :=
  mutualInfo x (outside M) (M S)

namespace Bounded

variable (m : Bounded M Ω)
include m

omit m in
theorem rest_pair (hu : Disjoint U A) :
    Disjoint U (U ∪ A)ᶜ ∧ Disjoint A (U ∪ A)ᶜ ∧
    U ∪ (U ∪ A)ᶜ = Aᶜ ∧ A ∪ (U ∪ A)ᶜ = Uᶜ := by
  have hd := disjoint_union_left.mp (disjoint_compl_right (a := U ∪ A))
  refine ⟨hd.1,hd.2,?_,?_⟩ <;> ext i <;>
    have h : i ∈ U → i ∈ A → False := fun hi => disjoint_left.mp hu hi <;>
    simp only [mem_union,mem_compl] <;> tauto

theorem ring_pair (hu : Disjoint U A)
    (h : Exact M U) (ha : Exact M A) (hv : Exact M (U ∪ A))
    (hw : Exact M Uᶜ) (hy : Exact M (U ∪ A)ᶜ) :
    Opposite (M U) (outside M) (M A) (M (U ∪ A)ᶜ) ∧
    Opposite (M U) (M (U ∪ A)ᶜ) (M A) (outside M) := by
  obtain ⟨_,_,hl,hr⟩ := rest_pair hu
  have he : cap (M U) (M A) = join (outside M) (M (U ∪ A)ᶜ) := by
    rw [cap,← m.union,← hy.dual,compl_compl]
  have hd : cap (join (outside M) (M (U ∪ A)ᶜ)) (M A) = M U := by
    rw [cap,join_assoc,← m.union,union_comm,hr]
    simpa only [Exact,cap,compl_compl] using hw
  refine ⟨⟨?_,he,hd,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · rw [cap,← m.union,← m.union,union_assoc,union_comm (U ∪ A)ᶜ,← union_assoc,
      union_compl,outside]
  · rw [← m.union,hl]
    exact ha
  · rw [cap,join_comm (M U),join_assoc,← m.union]
    exact hv
  · rw [he,join_comm]
  · rw [join_comm (M (U ∪ A)ᶜ)]
    exact hd
  · rw [cap,← m.union,union_comm,hr,h.dual,join_comm]

variable [TopologicalSpace.SeparableSpace H]

theorem outer_cross (hx : ‖x‖ = 1)
    (hu : Disjoint U A) (hv : Disjoint U B) (ha : Disjoint A B)
    (h : Exact M U) (h₁ : Exact M (U ∪ A)) (h₂ : Exact M (U ∪ B))
    (h₃ : Exact M (U ∪ A ∪ B))
    (hf : FiniteInfo x (outside M) (M (U ∪ A ∪ B))) (hd : observed M x U A B ≠ ⊤) :
    four (outerInfo M x) U A B =
      (observed M x U A B).toReal - (observed M x (rest U A B) A B).toReal := by
  have hU : join (join (M U) (M B)) (M A) = M (U ∪ A ∪ B) := by
    rw [← m.union,← m.union,union_assoc,union_comm B A,← union_assoc]
  rw [m.measured] at hd
  have he := (m.opposite hu hv ha h h₁ h₂ h₃).cross m.vacuum hx (m.test A)
    (m.triple hu hv ha) (m.outer hu) (m.triple (rest_left ..) (rest_right ..) ha)
      (m.apart B).symm (hU.symm ▸ hf) hd
  rw [hU,← m.union,← m.union,← m.measured,← m.measured] at he
  exact he

theorem outer_shell (hx : ‖x‖ = 1) (hu : Disjoint U A)
    (h : Exact M U) (ha : Exact M A) (hv : Exact M (U ∪ A))
    (hw : Exact M Uᶜ) (hy : Exact M (U ∪ A)ᶜ)
    (hf : FiniteInfo x (outside M) (M (U ∪ A)))
    (hg : FiniteInfo x (M A) (M (U ∪ A)).commutant) :
    2 * mutualInfo x (M A) (M (U ∪ A)).commutant =
      (observed M x U A (U ∪ A)ᶜ).toReal + (observed M x ∅ A (U ∪ A)ᶜ).toReal +
        outerInfo M x A + outerInfo M x (U ∪ A) - outerInfo M x U := by
  obtain ⟨h₁,h₂⟩ := m.ring_pair hu h ha hv hw hy
  obtain ⟨hl,hr,_⟩ := rest_pair hu
  have he : (M (U ∪ A)).commutant = join (M (U ∪ A)ᶜ) (outside M) := by
    rw [join_comm,← hy.dual,compl_compl]
  rw [he] at hg
  have ht := shell m.vacuum hx (m.test A) (m.triple hu hl hr) (m.outer hu)
    (m.apart _).symm h₁ h₂ ((m.union U A) ▸ hf) hg
  rw [he,m.measured,m.measured,
    ordinary hx (m.triple (disjoint_empty_left _) (disjoint_empty_left _) hr)
      (m.local_comm (disjoint_empty_left _)) (m.mono (empty_subset ..))
      (hg.mono hx le_rfl (le_join_left ..))]
  rwa [← m.union] at ht

end Bounded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity
