module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree.Sum

/-! Every positive iterate is a single private channel on the terminal
cube. The field reader is unchanged, while its inverse prediction is
preceded by a sum over all fine translations on the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference Meet MeasureTheory Filter Stress Critical
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extent grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} {a Δ : ℝ}

open Reading Reading.Orbit Restart.Layer LocalTest

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {μ : FieldLaw 2} {W : Reader A} {q : Letters A} {hk : K.push q = q}

theorem tree (hk : K.push q = q) (e : Estimates hk) (hh : Homogeneous q)
    (hc : Mixing.Interior K) (hμ : ConformalLaw μ Δ) (hw : Realizes μ Δ K q W a) (t : ℕ) :
    let r := Tree.extent m t
    ∃ J : Channel (width r) A, ∃ hj : J.push q = q,
      Mixing.Interior J ∧ (∀ i ∈ J.cell, ‖i‖ + 1/2 ≤ (width r:ℝ)*a) ∧
      Realizes μ Δ J q W a ∧
      ∀ F : regular hk, ((advance hh e ^ (t+1)) F).val =
        ∑ i ∈ box r, Orbit.step hj (Restart.Layer.translate hh i F.val) := by
  obtain ⟨J,hi,hs,hm,he⟩ := compressed hc hw.margin t
  have hj := stationary_tree hk hc hi he
  refine ⟨J,hj,hi,hs,realization hc hμ hw hi hm he,fun F => ?_⟩
  rw [whole hh e]
  exact Finset.sum_congr rfl fun _ _ => posterior_tree hk hc hi he hj _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
