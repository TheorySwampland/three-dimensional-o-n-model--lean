module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ClearBook

/-! Every integral period and every lattice power allow equivariant rounding at the prescribed cell radius. Padding slots have no affected legs. -/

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

open Selection.Network.Flow (Frame Ends Spectrum)
open Selection.Network.Flow.Slot (scale)
open Selection.Network.Eliminate (low averaged)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {κ : Type} [Fintype κ] {P : ℝ}
    {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}

theorem free_frame {F : Frame κ} {c : κ → Label a b →₀ ℝ}
    {d : κ → Mobius.Table.Outside →₀ ℝ} {δ : ℝ} {τ : Spacing}
    (hc : freeBook s e c)
    (he : F.ends = Ends.code (averaged s.system s.orthogonal e c) d δ τ)
    {β : ℕ} (hp : F.period = β) (w : ℕ) :
    ClearAt F (scale F w).val := by
  let B := β^F.long
  have hB : F.ratio.val = (B:ℝ) := by
    change F.period ^ F.long = _
    rw [hp,Nat.cast_pow]
  intro m j
  have hz : (width m:ℝ) * ((scale F j).val / (scale F w).val) =
      ((width m * B^w:ℕ):ℝ) / ((B^j:ℕ):ℝ) := by
    rw [Flow.Slot.scale_val,Flow.Slot.scale_val,hB,div_inv_eq_mul,Nat.cast_mul,Nat.cast_pow B w,
      Nat.cast_pow B j,div_eq_mul_inv,mul_comm ((B:ℝ)^j)⁻¹,mul_assoc]
  suffices ∀ i a, Clear ((((width m * B^w:ℕ):ℝ) / ((B^j:ℕ):ℝ)) •
      (F.ends.inner i).point a) by
    intro i a
    rw [smul_smul,hz]
    exact this i a
  rw [he]
  intro i
  change ∀ a, Clear (_ • (Ends.inward _ _ ((Fintype.equivFin _).symm i)).point a)
  cases (Fintype.equivFin _).symm i with
  | inl x => exact fun a => hc x.val x.property a _ _
  | inr x => exact fun a => Fin.elim0 a

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
