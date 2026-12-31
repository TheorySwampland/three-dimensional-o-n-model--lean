module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Clip

/-! The cost of replacing a polynomial by a bounded observable is controlled in the ordinary probability space of the same law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Multiple.Expansion.Window Filter
open Network.Flow.Cut (clip abs_clip measurable_clip)
open Uniqueness.Rank.Radial.Wall.Read (atom)

variable {ι : Type} [Fintype ι] {A : Table ι} {G : Reference.Source} {L : ℝ}
    (s : Data Q K Δ)

include s in
theorem table_vector (ha : A.valid) {v : Hall K Δ} (hv : Reads Q A id v) :
    v = Table.vector (magneticExtension K) Δ A := by
  apply equal_of_reads s.conformal
  intro w
  rw [hv,Window.radial_eq s.conformal (show (atom w).val.valid from w.valid),real_inner_comm]
  let b := Table.ofWords (fun _ : Unit => w) (fun _ => 1)
  have hb : b.valid := Table.ofWords_valid _ _
  have hg := Table.gram s.products s.moments s.conformal hb ha
  have he : Table.vector (magneticExtension K) Δ b = Block.vector (magneticExtension K) Δ w.block := by
    rw [Table.vector,Fintype.sum_unique]
    exact one_smul _ _
  rw [he] at hg
  refine Eq.trans ?_ hg.symm
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have hv : (b.invert Δ).value ω = (w.block.invert Δ).value ω := by
    rw [Table.value,Fintype.sum_unique]
    exact one_mul _
  change A.value ω * (w.block.invert Δ).value ω = (b.invert Δ).value ω * A.value ω
  rw [hv,mul_comm]

theorem clipping (hreg : Reference.Generates G Q) (ha : A.valid) (hL : 0 < L) :
    ∃ y, Test s (fun ω => clip L (A.value ω)) y ∧
      ‖Table.vector (magneticExtension K) Δ A - y‖^2 ≤
        ∫ ω, (A.value ω - clip L (A.value ω))^2 ∂Q.toMeasure := by
  have hm : Measurable A.value :=
    (local_value ha.region).mono (Planar.Recovery.Strong.Magnetic.info_le _) le_rfl
  have hx : MemLp A.value 2 Q.toMeasure :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
      (Table.square_integrable s.products A)
  have hy : MemLp (clip L ∘ A.value) 2 Q.toMeasure :=
    MemLp.of_bound ((measurable_clip L).comp hm).aestronglyMeasurable L
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (abs_clip hL.le _))
  obtain ⟨P,hP,hp⟩ := unit_read s hreg ha measurable_id hx
  obtain ⟨F,hF,hf⟩ := unit_read s hreg ha (measurable_clip L) hy
  refine ⟨_,reads_test s hreg ha (measurable_clip L) hy hf,?_⟩
  rw [← table_vector s ha hp,← map_sub]
  refine (pow_le_pow_left₀ (norm_nonneg _) (inward_norm s 0 unitWidth (P-F)) 2).trans_eq ?_
  have he : ((P-F : Inner Q 0 unitWidth) : Ambient Q) =ᵐ[Q.toMeasure]
      (fun ω => A.value ω - clip L (A.value ω)) := by
    filter_upwards [Lp.coeFn_sub (P : Ambient Q) (F : Ambient Q),hP,hF] with ω h h₁ h₂
    exact h.trans (congrArg₂ (· - ·) h₁ h₂)
  change ‖((P-F : Inner Q 0 unitWidth) : Ambient Q)‖^2 = _
  rw [← real_inner_self_eq_norm_sq,inner_ae he he]
  simp only [sq]

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
