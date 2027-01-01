module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Avoid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Smooth

/-! Annular labels avoiding all the specified ties still separate the radial Hilbert space. Use continuity along a single small contraction of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter QFTInfra.Foundation
open Selection.Network
open Selection.Network.Eliminate (Label pointVector turned)
open Selection.Letter.Packet.Field.Annulus.Symmetry (moved_point)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Stress Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Uniqueness.Rank.Radial.Projection (Separates combine)
open scoped Classical RealInnerProductSpace Topology

namespace Price

variable {a b Δ : ℝ} {Q : FieldLaw 2}

def freeVector (Q : FieldLaw 2) (Δ : ℝ) (w : FreeLabel a b) := pointVector Q Δ w.val

theorem free_inner (s : Selection.Letter.Packet.Field.Radial.System Q Δ)
    (v : space Q Δ) (hv : ∀ w : FreeLabel a b, ⟪freeVector Q Δ w,v⟫ = 0)
    (w : Word) (hw : ∀ i, a < QFTInfra.Foundation.radius (w.point i) ∧ QFTInfra.Foundation.radius (w.point i) < b) :
    ⟪vector (magneticExtension (normalizedKernel Q)) Δ w,v⟫ = 0 := by
  let G := magneticExtension (normalizedKernel Q)
  let f (t : ℝ) := ⟪state G Δ w.label (t • w.point),v⟫
  have hc : ContinuousAt f 1 := by
    have hm : ContinuousAt (state G Δ w.label) ((1:ℝ) • w.point) := by
      rw [one_smul]
      exact (state_smooth s.geometry.conformal w.label w.good).continuousAt
    exact (hm.comp (f := fun t : ℝ => t • w.point)
      (continuousAt_id.smul continuousAt_const)).inner continuousAt_const
  rw [vector_eq_state]
  suffices f 1 = 0 by simpa only [f,one_smul] using this
  by_contra he
  have hd : ∀ᶠ t : ℝ in 𝓝 1, ∀ i,
      t * QFTInfra.Foundation.radius (w.point i) ∈ Set.Ioo a b := by
    refine eventually_all.mpr fun i => ?_
    exact (continuous_id.mul continuous_const).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by change (1:ℝ) * QFTInfra.Foundation.radius (w.point i) ∈ _; rw [one_mul]; exact hw i))
  have H := ((hc.eventually_ne he).and (eventually_gt_nhds zero_lt_one)).and hd
  obtain ⟨l,u,hlu,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp H
  obtain ⟨t,ht,hfree⟩ := below_one w hlu.1
  obtain ⟨⟨ht',ht₀⟩,hb⟩ := hu ⟨ht.1,ht.2.trans hlu.2⟩
  have hg := w.good.shrink ht₀ ht.2.le
  have hl (i : Fin w.length) : QFTInfra.Foundation.radius ((t • w.point) i) ∈ Set.Ioo a b := by
    rw [Pi.smul_apply,Geometry.radius_smul ht₀.le]
    exact hb i
  let p : Label a b := ⟨hg.word w.label,hl⟩
  apply ht'
  have H₀ := hv ⟨p,hfree⟩
  rw [freeVector,pointVector,vector_eq_state] at H₀
  exact H₀

theorem free_separates (s : Selection.Letter.Packet.Field.Radial.System Q Δ)
    (h : Dense ((Submodule.span ℝ (Template.annulus Q Δ a b)) : Set (space Q Δ))) :
    Separates ⊤ (freeVector Q Δ (a := a) (b := b)) := by
  intro v _ hv
  have ht := Submodule.topologicalClosure_eq_top_iff.mp
    (Submodule.dense_iff_topologicalClosure_eq_top.mp h)
  suffices v ∈ (Submodule.span ℝ (Template.annulus Q Δ a b))ᗮ by
    rwa [ht,Submodule.mem_bot] at this
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    exact free_inner s v hv w hw
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
  | smul c x _ hx => rw [real_inner_smul_left,hx,mul_zero]

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
