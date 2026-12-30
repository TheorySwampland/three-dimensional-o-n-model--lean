module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Patch

/-! Read magnetic pulses on an ambient spacetime through a local isometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis.MagneticNet (LocalEmbedding)
open UniqueCFT.Modular.Inclusion (Ground)
open Infrared (cluster)
open scoped Topology

variable {S : LatticeFamily} {P Q : FieldLaw 2} {G : ℝ → ℝ} {η c C D : ℝ}

open Equator.Projection.Inversion (region)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {N : Ground E} {q : ℝ}

/-- A magnetic space need only embed as a closed subspace of the physical one. -/
def Extension (N : Ground E) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (B : Ground H) (J : E →ₗᵢ[ℂ] H), Nonempty (Spacetime B) ∧ LocalEmbedding N B J

theorem Extension.power (e : Extension N) (hp : MagneticPulses Q N)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hq : 0 < q) (hy : 0 < line Q 1)
    (hm : ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q) := by
  obtain ⟨_,_,_,_,_,_,⟨L⟩,he⟩ := e
  obtain ⟨_,_,_,hM,hw,hr,ha,hΩ,hl⟩ := hp
  exact Surface.power L he hS hg hη hc hC hQ hM hw hr ha hΩ hl hq hy hm

theorem Extension.patch (e : Extension N) (hp : MagneticPulses Q N)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) : Patch Q := by
  obtain ⟨_,_,_,_,_,_,⟨L⟩,hL⟩ := e
  obtain ⟨M,W,A,hM,hw,hr,ha,hΩ,hl⟩ := hp
  intro Δ hlo hhi he
  have hy : line Q 1 = 1/2 := by
    have h := component Q one_pos
    rw [he 1 one_pos,Real.one_rpow] at h
    linarith only [h]
  have hline (r : ℝ) (hr : 0 < r) : line Q r = line Q 1 * r ^ (-(2*Δ)) := by
    have h := component Q hr
    rw [he r hr,neg_mul] at h
    rw [hy]
    linarith only [h]
  refine ⟨M,W,0,region,hM,Equator.Projection.Shift.region_nhds,Set.Subset.refl _,?_⟩
  simpa only [mul_div_cancel_left₀ Δ (by norm_num : (2:ℝ) ≠ 0)] using
    Surface.comparison L hL hS hg hη hc hC hQ hM hw hr ha hΩ hl
      (by linarith only [hlo]) (by linarith only [hhi]) (by linarith only [hy]) hline


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient
end
