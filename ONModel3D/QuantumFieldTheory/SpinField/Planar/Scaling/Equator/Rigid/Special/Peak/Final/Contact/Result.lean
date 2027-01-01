module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Contact.Visit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The logarithmic cost is chosen before the common
aperture ratio. Only the optical panel needs to be built on the
small curvature window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Contact

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile (bump bump_smooth bump_compact bump_deriv_support smooth_zero smooth_deriv)
variable {c d : Point 2} {B C D A H J K R E M U V h : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {δ γ C₀ L : ℝ}
open Peak (Sample)

theorem general (h : Single.Geometric o) : General o := by
  obtain ⟨δ,hδ,C₀,hC,B,hB,K,hK,hg⟩ := h
  obtain ⟨model,R,_,A,_,hp'⟩ := Single.panels o hB hK
  obtain ⟨Y,hY⟩ := smooth hν
  obtain ⟨Z,hZ⟩ := Optics.constants hν
  obtain ⟨L,hL,he⟩ := (mild (B+1) R K (o.R.K+2) Y Z).bound
  refine ⟨L,hL,min δ (1/8),
    ⟨lt_min hδ.1 (by norm_num),(min_le_left ..).trans hδ.2⟩,C₀,hC,fun r hr => ?_⟩
  have hm : ∀ᶠ γ in 𝓝[>] (0:ℝ), γ ∈ Ioc (0:ℝ) (δ*r.b_f) :=
    Ioc_mem_nhdsGT (mul_pos hδ.1 hr.field.1)
  filter_upwards [hm] with γ hγ
  obtain ⟨N,η,hη,hi⟩ := hg r (Scene.relax hr (min_le_left ..) le_rfl) γ hγ
  obtain ⟨η',hη',N',hj⟩ := hp' r (Scene.relax hr (min_le_right ..) hC) γ hγ.1
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((tendsto_id.const_mul_atTop hγ.1).eventually he)
  obtain ⟨N₀,η₀,hη₀,hd⟩ := Scene.Late.deep o M
  refine ⟨max N (max N' N₀),min η (min η' η₀),lt_min hη (lt_min hη' hη₀),?_⟩
  intro z hz ht hu
  have h₁ := max_le_iff.mp ht
  have h₂ := max_le_iff.mp h₁.2
  have h₃ := le_min_iff.mp hu
  have h₄ := le_min_iff.mp h₃.2
  exact visit rfl hY hZ hz hγ.1 (hj _ hz h₂.1 h₄.1) (hi _ hz h₁.1 h₃.1)
    (hM _ (hd _ hz h₂.2 h₄.2))

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
