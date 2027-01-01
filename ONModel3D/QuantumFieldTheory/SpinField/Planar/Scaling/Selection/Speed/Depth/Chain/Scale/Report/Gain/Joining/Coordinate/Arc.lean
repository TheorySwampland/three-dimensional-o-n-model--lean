module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Strong.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Strong.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Gap

/-! Restrict the field and marked orbit data to a common set of
good indices. The physical cutoff lies strictly above degree three
and below the next spectral layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Equator.Rigid (normalizedKernel normalizedLaw)
open Network.Eliminate (low)
open Network.Flow.Cut (Combination)
open Spherical (labels Strong Weak CompactBound Fourth Arbitrary Motion)
open Spherical.Forecast (layer)

variable {I T : Type} {l : Filter I} {P : I → FieldLaw 2}
    {k : I → Kernel 2} {δ : I → ℝ} {S : Set I} {D : ℝ}

structure Arc (l : Filter I) (P : I → FieldLaw 2) (k : I → Kernel 2) (δ : I → ℝ)
    (Q : FieldLaw 2) (Δ : ℝ) : Prop where
  base : Network.Flow.Spectrum Q Δ
  motion : Motion l P k δ (normalizedLaw Q) (normalizedKernel Q) Δ
  compact : CompactBound l k δ
  fourth : Fourth l P
  cut : Arbitrary l k δ Q Δ

theorem Arc.along (h : Arc l P k δ Q Δ) {b : T → I} {f : Filter T} (hb : Tendsto b f l) :
    Arc f (P ∘ b) (k ∘ b) (δ ∘ b) Q Δ := by
  refine ⟨h.base,⟨h.motion.base,hb.eventually h.motion.near,h.motion.exponent.comp hb,
    fun x y => (h.motion.pair x y).comp hb⟩,?_,?_,?_⟩
  · intro n a S hS hg
    obtain ⟨C,hC,hc⟩ := h.compact n a S hS hg
    exact ⟨C,hC,hb.eventually hc⟩
  · intro w
    obtain ⟨C,hC,hc⟩ := h.fourth w
    exact ⟨C,hC,hb.eventually hc⟩
  · intro D hD
    obtain ⟨B,hB,r,hr,hr',n,c,d,ht⟩ := h.cut D hD
    refine ⟨B,hB,r,hr,hr',n,c,d,fun x y => (ht.pair x y).comp hb,ht.unit,?_,
      hb.eventually ht.nearby⟩
    intro x y
    obtain ⟨C,hC,hc⟩ := (ht.marked x y).bound
    exact ⟨fun n => ((ht.marked x y).point n).comp hb,C,hC,hb.eventually hc⟩

theorem cut_height (s : Network.Flow.Spectrum Q Δ) :
    ∃ p > (3:ℝ), ∃ D > p, low Q Δ p = low Q Δ 3 ∧ low Q Δ D = low Q Δ 3 := by
  obtain ⟨η,hη,he⟩ := Network.Height.band_eq s.system 3
  obtain ⟨p,hp,hp'⟩ := exists_between (lt_add_of_pos_right (3:ℝ) hη)
  exact ⟨p,hp,3+η,hp',he _ hp.le hp'.le,he _ (le_add_of_nonneg_right hη.le) le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
