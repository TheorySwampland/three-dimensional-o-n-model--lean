module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Partial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Transfer

/-! A local reading stays inside the fine table even at the outermost
charged cell. Only the width of one cell enters its moment bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Trial (Joint)
open Draw (Tape Cell)
open Real (exp log)
open scoped Classical

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine grid)

variable {Ω Θ A B : Type} [Fintype Ω] [Fintype Θ] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    {p : Letters A} {q : Letters B} {m R R' L L' k : ℕ} {i : Site}
    {J : Joint Ω Θ A B R' R} {F : ∀ j, Word A j → ℝ} {d D : ℝ}

theorem room (h : combine (8*R) m ≤ 8*R') (ha : Trial.Radius (width m) L' L)
    (hr : L ≤ R) (hi : i ∈ box (3*R+2*L)) {z : Site} (hz : z ∈ box m) :
    StatisticalMechanics.move (Tape.point m i z) (box (3*L')) ⊆ box (8*R') := by
  have hu : Draw.Ratio (width m) 0 0 L' L := by
    rcases ha with ⟨he,h₁,_⟩|⟨he,_,h₂⟩
    · exact .inl ⟨he,le_rfl,h₁⟩
    exact .inr ⟨he,le_rfl,h₂⟩
  have hc : Tape.point m i z ∈ box (combine (3*R+2*L) m) :=
    (grid (3*R+2*L) m (⟨i,hi⟩,⟨z,hz⟩)).property
  intro j hj
  refine Draw.reach hj hc (le_trans ?_ h)
  have hw := Nat.mul_le_mul_right (width m) (show 2*L+(3*R+2*L) ≤ 8*R by omega)
  rw [Nat.add_mul] at hw
  unfold combine
  have := hu.pad
  omega

theorem block_moment (h : combine (8*R) m ≤ 8*R') (ha : Trial.Radius (width m) L' L)
    (hr : L ≤ R) (hi : i ∈ box (3*R+2*L)) (he : J.Exact p q)
    (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x)
    (hk : 1 ≤ k) (hd : 0 < d) (hf : Decays p k d D F) :
    Moment J.Q k ((box m).card*D) (Tape.block J m F L' i) := by
  have hD : 0 ≤ D := by simpa only [sum_empty] using Feedback.layer_total hd hf ∅
  exact Moment.sum (box m) (F := fun z x =>
    Reflect.partialField F (3*L') (Reference.shift (Tape.point m i z) (Carrier.extend (J.X x))))
    hk hD fun _ hz => partial_moment he hh hp (room h ha hr hi hz) hk hd hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
