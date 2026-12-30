module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Pulse.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Lift.Weak

/-! Pass weak commutation from the bounded local letters to the
strongly convergent words. No cyclicity in the ambient space is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero moveEquiv)
open scoped InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Probe.Traces hm} {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

open Filter
open Equator.Rigid.Special.Axis.Probe (Letter level_pos)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {G : Ground H} {S : LatticeFamily} (hS : IsRawField S) (hQ : Q ∈ family S)
    (h : Wick T C Ω B) (a : Location G C B)

include hS hQ h a

theorem weak {O : Set UniqueCFT.Geometry.Wedge.Point}
    {K : H →L[ℂ] H} (hK : K ∈ (G.net.alg O).commutant)
    (u v : List Letter) (b : Letter) (hb : b.LocalIn O)
    (Z : List Letter → cyclic C Ω B)
    (hZ : ∀ w, Tendsto (fun n => h.restrict.product n w (origin C Ω B)) atTop (𝓝 (Z w))) :
    ⟪K (Z u).val,(Z (b::v)).val⟫_ℂ = ⟪K (Z (b::u)).val,(Z v).val⟫_ℂ := by
  refine Probe.Traces.inner_limit_eq (cyclic C Ω B).subtypeₗᵢ K hZ u (b::v) (b::u) v ?_
  intro n
  obtain ⟨D,hD,hself,hact⟩ := local_pulse hS hQ h a hb (level_pos n)
  have hcomm : D * K = K * D := VonNeumannAlgebra.mem_commutant_iff.mp hK D hD
  let Y (w : List Letter) := (h.restrict.product n w (origin C Ω B)).val
  have hcons (w : List Letter) : Y (b::w) = D (Y w) := by
    dsimp only [Y]
    rw [hact,h.restrict.product_cons,mul_apply_eq_comp]
  change ⟪K (Y u),Y (b::v)⟫_ℂ = ⟪K (Y (b::u)),Y v⟫_ℂ
  rw [hcons v,hcons u,← (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself).apply_clm,
    ← mul_apply_eq_comp,hcomm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
