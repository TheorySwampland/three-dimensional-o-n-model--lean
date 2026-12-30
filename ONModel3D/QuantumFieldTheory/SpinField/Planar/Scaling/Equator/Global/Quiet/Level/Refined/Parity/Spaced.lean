module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Ring

/-! The same finite primitive serves all tested regions and all
auxiliary grids. Recovering a cut or a ring requires separation at
the primitive scale and at the grid scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity

open Filter UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x Ω : H} {ι : Type*} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {U A B S : Finset ι} {f : Finset ι → ℝ}

open Refined.Valuation Finset

variable {test wide : ι → ι → Prop} {p : Grid ι}

structure Tested (M : Finset ι → VonNeumannAlgebra H) (x Ω : H)
    (wide : ι → ι → Prop) (f : Finset ι → ℝ) : Prop where
  base : Bounded M Ω
  unit : ‖x‖ = 1
  reads : ∀ {U A B}, Cut wide (fun _ => True) U A B →
    Represents M x Ω f U A B ∧ observed M x U A B ≠ ⊤ ∧ observed M Ω U A B ≠ ⊤

def Far (wide : ι → ι → Prop) (p : Grid ι) (A B : Finset ι) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, wide i j ∧ p.separated i j

def Within (M : Finset ι → VonNeumannAlgebra H) (x Ω : H) (S : Finset ι) : Prop :=
  FiniteInfo x (outside M) (M S) ∧ FiniteInfo Ω (outside M) (M S)

theorem Within.mono (h : Within M x Ω S) (m : Bounded M Ω) (hx : ‖x‖ = 1)
    (hi : U ⊆ S) : Within M x Ω U :=
  ⟨h.1.mono hx le_rfl (m.mono hi),h.2.mono m.vacuum.unit le_rfl (m.mono hi)⟩

variable [TopologicalSpace.SeparableSpace H]

theorem exists_tested (m : Bounded M Ω) (d : Separation test wide) (hx : ‖x‖ = 1)
    (u : Valuation.Finite test (fun _ => True) M x)
    (v : Valuation.Finite test (fun _ => True) M Ω) :
    ∃ f, Tested M x Ω wide f := by
  obtain ⟨f,hf⟩ := m.toPartition.primitive d hx m.vacuum.unit u v
  exact ⟨f,m,hx,fun h => ⟨hf _ _ _ h,u.groups m.toPartition d hx (h.mono d),
    v.groups m.toPartition d m.vacuum.unit (h.mono d)⟩⟩

theorem Tested.cross (t : Tested M x Ω wide f)
    (hu : Disjoint U A) (hv : Disjoint U B) (ha : Disjoint A B)
    (h : Exact M U) (h₁ : Exact M (U ∪ A)) (h₂ : Exact M (U ∪ B))
    (h₃ : Exact M (U ∪ A ∪ B)) (hm : Within M x Ω (U ∪ A ∪ B))
    (hd : Far wide p A B) : Represents M x Ω (single M x Ω p f) U A B := by
  have he : Cut wide (fun _ => True) U A B :=
    ⟨trivial,hu,hv,fun i hi j hj => (hd i hi j hj).1⟩
  obtain ⟨hc,hx,hΩ⟩ := t.reads he
  exact t.base.single_cross t.unit hu hv ha h h₁ h₂ h₃ ⟨hm.1,hx⟩ ⟨hm.2,hΩ⟩
    (fun i hi j hj => (hd i hi j hj).2) hc (t.reads (rest_cut he)).1

theorem Tested.pair (t : Tested M x Ω wide f) (ha : Disjoint A B)
    (h₁ : Exact M A) (h₂ : Exact M B) (h₃ : Exact M (A ∪ B))
    (hf : FiniteInfo x (M A) (M B)) (hg : FiniteInfo Ω (M A) (M B))
    (hm : Within M x Ω (A ∪ B)) (hd : Far wide p A B) :
    let u := single M x Ω p f
    u A + u B - u (A ∪ B) = Form.joint (M A) (M B) x Ω - mutualInfo Ω (M A) (M B) := by
  refine t.base.single_pair t.unit ha hf hg hm.1 hm.2 ?_
  exact t.cross (disjoint_empty_left _) (disjoint_empty_left _) ha t.base.empty
    (by rwa [empty_union]) (by rwa [empty_union]) (by rwa [empty_union]) (by rwa [empty_union]) hd

theorem Tested.ring (t : Tested M x Ω wide f) (hu : Disjoint U A)
    (h : Exact M U) (ha : Exact M A) (hv : Exact M (U ∪ A))
    (hw : Exact M Uᶜ) (hy : Exact M (U ∪ A)ᶜ)
    (ht : truncateRail (M (U ∪ A)) (M A) = M U)
    (hf : FiniteInfo x (M A) (M (U ∪ A)).commutant)
    (hg : FiniteInfo Ω (M A) (M (U ∪ A)).commutant)
    (hm : Within M x Ω (U ∪ A)) (hd : Far wide p A (U ∪ A)ᶜ) :
    let u := single M x Ω p f
    u A + u (U ∪ A) - u U = Form.exterior (M A) (M (U ∪ A)) x Ω -
      mutualInfo Ω (M A) (M (U ∪ A)).commutant := by
  have he : ∀ i ∈ A, ∀ j ∈ (U ∪ A)ᶜ, wide i j := fun i hi j hj => (hd i hi j hj).1
  have hl : Cut wide (fun _ => True) U A (U ∪ A)ᶜ :=
    ⟨trivial,hu,(Bounded.rest_pair hu).1,he⟩
  have hr : Cut wide (fun _ => True) ∅ A (U ∪ A)ᶜ :=
    ⟨trivial,disjoint_empty_left _,disjoint_empty_left _,he⟩
  exact t.base.single_ring t.unit hu h ha hv hw hy ht ⟨hm.1,hf⟩ ⟨hm.2,hg⟩
    (fun i hi j hj => (hd i hi j hj).2) (t.reads hl).1 (t.reads hr).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity
