module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Cut

/-! Split the Haar coordinates of a magnetic square into a rim and
an interior. The two pieces may be chosen independently at each
lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

abbrev Mask (h : ℕ) := Patch h → Prop

variable (S : Mask h)

abbrev Rim := {x : Patch h // S x}
abbrev Core := {x : Patch h // ¬S x}
abbrev Outer := Config (Rim S)
abbrev Space := Plane (Core S)
abbrev Ensemble := Lp (Space S) 2 (prior (Rim S))

def separate : Config (Patch h) ≃ₜ Outer S × Config (Core S) :=
  Homeomorph.piEquivPiSubtypeProd S (fun _ => Spin 2)

def slice (f : Test (Patch h)) : C(Outer S,Test (Core S)) :=
  ContinuousMap.curry ⟨_,f.continuous.comp (separate S).symm.continuous⟩

def sections (f : Test (Patch h)) : Ensemble S :=
  ContinuousMap.toLp 2 (prior (Rim S)) ℝ
    (⟨fun z => lift (slice S f z),lift.continuous.comp (slice S f).continuous⟩ :
      C(Outer S,Space S))

theorem sections_ae (f : Test (Patch h)) :
    ⇑(sections S f) =ᵐ[prior (Rim S)] fun z => lift (slice S f z) :=
  ContinuousMap.coeFn_toLp _ _

theorem integral (f : Test (Patch h)) :
    (∫ z, ∫ x, f ((separate S).symm (z,x)) ∂prior (Core S) ∂prior (Rim S)) =
      ∫ y, f y ∂prior (Patch h) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Patch h => Spin 2) S
  have hm : MeasurePreserving e.symm
      ((prior (Rim S)).prod (prior (Core S))) (prior (Patch h)) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ => sphereLaw 2) S).symm
  let F := f ∘ (separate S).symm
  have hc : Continuous F := f.continuous.comp (separate S).symm.continuous
  have hi : Integrable F ((prior (Rim S)).prod (prior (Core S))) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact (integral_prod F hi).symm.trans (hm.integral_comp e.symm.measurableEmbedding _)

theorem inner (f g : Test (Patch h)) :
    ⟪sections S f,sections S g⟫_ℝ = ⟪lift f,lift g⟫_ℝ := by
  rw [L2.inner_def,inner_lift]
  refine Eq.trans (integral_congr_ae ?_) (integral S (f*g))
  filter_upwards [sections_ae S f,sections_ae S g] with z hf hg
  rw [hf,hg,inner_lift]
  rfl

private theorem total_lift (u : Square.Space h)
    (ht : ∀ f : Test (Patch h), ⟪u,lift f⟫_ℝ = 0) : u = 0 := by
  have he : ⟪u,u⟫_ℝ = 0 := dense.induction_on (p := fun v => ⟪u,v⟫_ℝ = 0) u
    (isClosed_eq (by fun_prop) continuous_const) ht
  exact inner_self_eq_zero.mp he

theorem exists_map :
    ∃ R : Square.Space h →ₗᵢ[ℝ] Ensemble S, ∀ f, R (lift f) = sections S f :=
  transport _ _ total_lift (inner S)

def split : Square.Space h →ₗᵢ[ℝ] Ensemble S := (exists_map S).choose

theorem split_lift (f : Test (Patch h)) : split S (lift f) = sections S f :=
  (exists_map S).choose_spec f

theorem split_lift_ae (f : Test (Patch h)) :
    ⇑(split S (lift f)) =ᵐ[prior (Rim S)] fun z => lift (slice S f z) := by
  rw [split_lift]
  exact sections_ae S f

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
