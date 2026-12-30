module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Pulse.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lift.Total
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Lift.Isometry

/-! The real pulse limits identify the reconstructed magnetic
word vectors with vectors of the heat-generated Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical Critical.Interaction Filter MeasureTheory
open Critical.Vacuum (moment pairing)
open QFTInfra.WightmanAxiom
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (Letter)
open UniqueCFT.GNS.Spectrum.Wick (SameGram)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}
variable {S : LatticeFamily} {η c R : ℝ}
    (hS : IsRawField S) (hg : Growth η c R) (hη : 0 < η) (hc : 0 < c)
    (hR : 0 < R) (hQ : Q ∈ family S) (hline : Strict (line Q) η)
variable (hM : Reconstructs Q M W) {T : Probe.Traces hM.1}
    (h : Wick T C Ω B) (hd : cyclic C Ω B = ⊤)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i)
    (hw : A.Represents W) (hW : IsWightmanMultiplet W)

include hS hg hη hc hR hQ hline h hd hr had hw hW

theorem strong_lift :
    ∃ I : E →ₗᵢ[ℂ] H, I A.vacuum.val = Ω ∧
      ∀ w : List Letter, Tendsto (fun n => h.product n w Ω) atTop
        (𝓝 (I (A.vector (w.map Letter.entry)))) := by
  choose X hX using fun w => cauchySeq_tendsto_of_complete
    (product_cauchy hS hg hη hc hR hQ hline hM h hd w)
  let a (w : List Letter) := A.vector (w.map Letter.entry)
  have hGram : SameGram a X := by
    intro u v
    have hx := (product_pair_limit hS hg hη hc hR hQ hline hM h hd u v).comp
      tendsto_atTop_diagonal
    have he : moment W ((u.reverse ++ v).map Letter.entry) = ⟪a u,a v⟫_ℂ := by
      change _ = ⟪A.vector (u.map Letter.entry),A.vector (v.map Letter.entry)⟫_ℂ
      rw [← Equator.Projection.Reeh.pairing_vector hr had hw,pairing,Probe.Traces.reverse_entry,List.map_append]
    rw [he] at hx
    exact tendsto_nhds_unique ((hX u).inner (𝕜 := ℂ) (hX v)) hx
  let hdense := Transfer.letter_total hr had hw hW
  let I := hGram.isometry hdense
  refine ⟨I,?_,?_⟩
  · have h₀ : Tendsto (fun n => h.product n [] Ω) atTop (𝓝 Ω) := by
      simpa only [h.product_nil,one_apply_eq_self] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => Ω) atTop (𝓝 Ω))
    change I (a []) = _
    rw [hGram.isometry_apply hdense]
    exact tendsto_nhds_unique (hX []) h₀
  · intro w
    change Tendsto _ _ (𝓝 (I (a w)))
    rw [hGram.isometry_apply hdense]
    exact hX w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
