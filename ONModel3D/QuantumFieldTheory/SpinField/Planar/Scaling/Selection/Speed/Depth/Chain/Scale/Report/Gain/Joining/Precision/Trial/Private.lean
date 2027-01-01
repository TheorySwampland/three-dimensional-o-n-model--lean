module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint

/-! The actual full rule ignores all offsets outside its active
zone, by the identity of its Fourier expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center site site_inj Grading mesh_pos center_gap)
open Network.Flow.Slot (scale scale_lattice scale_le_one Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ)
local notation "r" => Subtype.val (scale F ℓ)

open Letter.Period.Magnetic.Report (zone Step vacuum)
open Letter.Period.Magnetic.Recovery
open Acceleration.Support (Space)

variable {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Reference.Channel (width m) A}
    (Y : A → Mass F u)

def active (m : ℕ) (q : ℝ) : Full.Child m q ↪ Grid m :=
  ⟨site (zone m q), site_inj _⟩

theorem private_mass (hi : Meet.Mixing.Interior K) (hk : S.weights.Realizes K S.mark S.r)
    (c : A) (w : Word A m) :
    (Meet.Terminal.rule hi 0 w).mass c =
      Full.probability K c (w ∘ active m S.r) := by
  let y : Site → A := Function.extend (fun i : Grid m => i.val) w (fun _ => c)
  let z := Full.fill c (w ∘ active m S.r)
  have hy (i : Grid m) : y i.val = w i :=
    Subtype.val_injective.extend_apply w _ i
  have he : Meet.Terminal.rule hi 0 w = K.rule (fun i => y i.val) :=
    congrArg K.rule (funext fun i => (hy (Meet.Terminal.cell hi i)).symm)
  rw [he,Full.probability]
  apply Complex.ofReal_injective
  rw [hk y c,hk z c]
  refine sum_congr rfl fun _ _ => congrArg (_ * ·) (prod_congr rfl fun i hi => ?_)
  have hz : z i.val = y i.val := by
    rw [hy]
    let j := (zone m S.r).equivFin ⟨i,hi⟩
    have hj : active m S.r j = i :=
      congrArg Subtype.val ((zone m S.r).equivFin.symm_apply_apply ⟨i,hi⟩)
    rw [← hj]
    exact (Full.position_inj m S.r).extend_apply _ _ j
  rw [hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
