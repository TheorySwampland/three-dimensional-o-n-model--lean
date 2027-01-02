module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Insert.Cover.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Gram
import Mathlib.Tactic.Linarith

/-! At one point and with one reader, the measured table
approximates all original program factors and all the ordinary
words in the inverse matrices, with no exception for near legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover

open Network Network.Flow WordJet
open Flow.Mark (Book Space)
open Magnetic.Word.Geometry (Ready)
open QFTInfra.Foundation (Point radius)
open Limb (lettersAt)
open Contact (Words)
open Graph.Measure (Capacity Mixed Old)
open Critical (Spacing)
open Reconcile.Dynamic (physical)
open scoped Classical

variable {κ : Type} {F : Frame κ} {t : F.Tone} {b : Book κ}
    {ε d E : ℝ} {j k K P : ℕ} {q : Sphere} {τ : Spacing}
    {L : Space Direction →ₗ[Direction] Direction} {f : Words t → Direction}

def Report (b : Book κ) (t : F.Tone) (j k P : ℕ) (ε : ℝ) (q : Sphere) (d : ℝ)
    (L : Space Direction →ₗ[Direction] Direction) (f : Words t → Direction) (E : ℝ) : Prop :=
  ∀ u : Words t, Ready ε t j u → Mixed (Old b t ε j q.1 d) P (u.map (lettersAt b t)) →
    testNorm k 1 (f u - physical b L t u) ≤ E

theorem all (hf : 4 ≤ F.protect) (hε : 0 ≤ ε) (hc : Capacity ε K) (hk : K ≤ P)
    (hd : d ≤ q.2.val) (he : Room.Entry F.protect F.ratio.val q τ t.val.val)
    (hr : Report b t j k P ε q d L f E) :
    ∀ u : Words t, Ready ε t j u → testNorm k 1 (f u - physical b L t u) ≤ E :=
  fun u hu => hr u hu (covered hf hε hc hk hd he b hu)

theorem full (hf : 4 ≤ F.protect) (hB : 4 ≤ F.ratio.val) (hε : 0 ≤ ε)
    (hc : Capacity ε K) (hk : K ≤ P) (he : Room.Entry F.protect F.ratio.val q τ t.val.val)
    (hr : Report b t j k P ε q (4*(q.2.val/F.ratio.val)) L f E) :
    ∀ u : Words t, Ready ε t j u → testNorm k 1 (f u - physical b L t u) ≤ E := by
  refine all hf hε hc hk ?_ he hr
  rw [← mul_div_assoc,div_le_iff₀ F.ratio.property,mul_comm 4]
  exact mul_le_mul_of_nonneg_left hB q.2.property.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover
end
