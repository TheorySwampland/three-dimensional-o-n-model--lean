module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Region.Definition

/-! The doubled window avoids both the sheet and all collisions on the clear set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

theorem Region.quad {a : Sheet} (R : Region a) {u : Location × Location} (h : u ∈ R.clear) :
    Good (Fin.append (four u) a.z) := by
  have hp := R.pair h.1.1
  have hq := R.pair h.1.2
  have ht : four u = Fin.append (two u.1) (two u.2) := by
    funext i
    fin_cases i <;> rfl
  have all (P : Point 2 → Prop) (hl : ∀ i, P (Fin.append (two u.1) a.z i))
      (hr : ∀ i, P (Fin.append (two u.2) a.z i)) :
      ∀ i, P (Fin.append (four u) a.z i) := by
    intro i
    cases i using Fin.addCases with
    | right j => rw [Fin.append_right]; simpa only [Fin.append_right] using hl (Fin.natAdd 2 j)
    | left i =>
      rw [Fin.append_left,ht]
      change Fin (2+2) at i
      cases i using Fin.addCases with
      | left i => rw [Fin.append_left]; simpa only [Fin.append_left] using hl (Fin.castAdd _ i)
      | right i => rw [Fin.append_right]; simpa only [Fin.append_left] using hr (Fin.castAdd _ i)
  refine ⟨?_,all (· ≠ 0) hp.2.1 hq.2.1,all (fun x => radius x < 1) hp.2.2 hq.2.2⟩
  obtain ⟨hl,hz,hlz⟩ := Fin.append_injective_iff.mp hp.1
  obtain ⟨hr,_,hrz⟩ := Fin.append_injective_iff.mp hq.1
  rw [ht]
  refine Fin.append_injective_iff.mpr ⟨Fin.append_injective_iff.mpr ⟨hl,hr,?_⟩,hz,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact h.2.1
    · exact R.separated h.1.1.1 h.1.2.2
    · exact (R.separated h.1.2.1 h.1.1.2).symm
    exact h.2.2
  · intro i j
    change Fin (2+2) at i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hlz i j
    | right i => rw [Fin.append_right]; exact hrz i j

theorem around (a : Sheet) {p : Location} (hp : Good (Fin.append (two p) a.z)) :
    ∃ R : Region a, p ∈ interior R.site := by
  have hc : Continuous (fun q => Fin.append (two q) a.z) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact (continuous_apply i).comp continuous_two
    | right i => simp only [Fin.append_right]; exact continuous_const
  have hd := ((good_open _).preimage hc).mem_nhds (x := p) hp
  rw [nhds_prod_eq] at hd
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hd
  obtain ⟨L,hl,hl',hL⟩ := local_compact_nhds hU
  obtain ⟨R,hr,hr',hR⟩ := local_compact_nhds hV
  refine ⟨⟨L,R,hL,hR,?_⟩,mem_interior_iff_mem_nhds.mpr (prod_mem_nhds hl hr)⟩
  intro x hx y hy
  exact hUV (Set.mk_mem_prod (hl' hx) (hr' hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial
end
