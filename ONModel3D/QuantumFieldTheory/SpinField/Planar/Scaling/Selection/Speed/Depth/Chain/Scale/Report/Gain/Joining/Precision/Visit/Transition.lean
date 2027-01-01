module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Child

/-! Compute the true channel mass using exactly the active
letters. The offsets outside the prescribed support disappear
before any graph norm is estimated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    (L : Layout F u v n) (H : Layout F q u k)
open MeasureTheory Critical Reference
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Field (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Stress.Multiple.Expansion.Window (placeTest_comp)
variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    (hμ : Stress.ConformalLaw μ Δ)

open Letter.Packet.Field.Overlap (marginal)
open Letter.Period.Magnetic.Packing (Grid)
open Meet.Terminal (rule)
open Chart.Child (active private_mass)

theorem transition (hi : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r) (U : Reader A) (ω : Field 2) (a : A) :
    ((Letter.Packet.Sensor.step Δ K U).law ω).mass a =
      ∑ x : Full.Child m S.r → A, Full.probability K a x *
        ∏ j, (U.law (child Δ m ω (Full.position m S.r j))).mass (x j) := by
  let _ : Nonempty A := ⟨a⟩
  let P := fun i : Grid m => U.law (child Δ m ω i.val)
  let e : ↥K.cell ↪ Grid m :=
    ⟨Meet.Terminal.cell hi,fun _ _ h => Subtype.ext (congrArg (fun z : Grid m => z.val) h)⟩
  have he := marginal P e (fun y => (K.rule y).mass a)
  have hf := marginal P (active m S.r) (Full.probability K a)
  have hx (x : Grid m → A) :
      (K.rule (x ∘ e)).mass a = Full.probability K a (x ∘ active m S.r) :=
    private_mass S hi hk a x
  simp only [hx] at he
  rw [Letter.Packet.Sensor.step,Law.bind_mass]
  refine (he.symm.trans hf).trans ?_
  exact sum_congr rfl fun x _ => mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
