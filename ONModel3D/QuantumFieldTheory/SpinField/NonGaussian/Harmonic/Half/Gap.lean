module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Cross

/-! Read a separated pair of words from either diagonal mirror after a common axial displacement. The two sides need only be separately injective. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half

open Filter MeasureTheory QFTInfra.Foundation Spatial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
   coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal)
open Critical.Rotation (MirrorState localSide)
open Critical.Vacuum (Gram gramForm)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}

open Critical.Rotation (Slice Cross rightPlane half normal tangent continuous_tangent)
variable {P Q : Frame} {Y Z c n τ : Point 2}

def pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α)
    (v : α → ℕ) (w u : Side P) (d : Point 2) : ℂ :=
  Cartesian.limit ν f v (Fin.append w.label u.label) (Fin.append w.color u.color)
    (Fin.append (P.mirror.reflect ∘ w.pos) (fun j => u.pos j + d))

structure Gap (w u : Side P) (Q : Frame) (c : Point 2) : Prop where
  left : ∀ i, Q.mirror.level (P.mirror.reflect (w.pos i)) < Q.mirror.level c
  right : ∀ j, 0 < Q.mirror.level (u.pos j) + Q.mirror.level c

variable {w u : Side P}

theorem gaps (w u : Side P) (h : 0 < Q.mirror.level Y) :
    ∀ᶠ r : ℝ in atTop, Gap w u Q (r • Y) := by
  have hh : Tendsto (fun r : ℝ => Q.mirror.level (r • Y)) atTop atTop := by
    simp_rw [Q.packet.level_smul]
    exact tendsto_id.atTop_mul_const h
  have hl := eventually_all.mpr (fun i => hh.eventually
    (eventually_gt_atTop (Q.mirror.level (P.mirror.reflect (w.pos i)))))
  have hr := eventually_all.mpr (fun j => hh.eventually
    (eventually_gt_atTop (-Q.mirror.level (u.pos j))))
  filter_upwards [hl,hr] with r h₁ h₂
  exact ⟨h₁,fun j => by linarith only [h₂ j]⟩

def Gap.first (g : Gap w u Q c) : Side Q where
  n := w.n
  label := w.label
  color := w.color
  pos i := Q.mirror.reflect (P.mirror.reflect (w.pos i)-c)
  injective := fun _ _ he =>
    w.injective (P.mirror.reflect.injective (sub_left_inj.mp (Q.mirror.reflect.injective he)))
  positive i := by
    rw [Q.packet.level_reflect,Q.packet.level_sub]
    exact neg_pos.mpr (sub_neg.mpr (g.left i))

def Gap.second (g : Gap w u Q c) : Side Q where
  n := u.n
  label := u.label
  color := u.color
  pos i := u.pos i + c
  injective := fun _ _ he => u.injective (add_right_cancel he)
  positive i := by rw [Q.packet.level_add]; exact g.right i

theorem Gap.entry_eq [f.NeBot] (g : Gap w u Q c) (h : Limit.Joint ν η f v)
    (a : Offset Q) :
    entry ν f v g.first (shift g.second a) = pair ν f v w u (c+c+a.val) := by
  let X := combine g.first (shift g.second a)
  have he : Fin.append (P.mirror.reflect ∘ w.pos) (fun j => u.pos j + (c+c+a.val)) =
      fun i => c + X i := by
    change Fin.append (P.mirror.reflect ∘ w.pos) (fun j => u.pos j + (c+c+a.val)) =
      fun i => c + Fin.append
        (fun j : Fin w.n => Q.mirror.reflect (Q.mirror.reflect (P.mirror.reflect (w.pos j)-c)))
        (fun j : Fin u.n => u.pos j + c + a.val) i
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left,Fin.append_left,Q.mirror.reflect_involutive]
      simp
    rw [Fin.append_right,Fin.append_right]
    abel
  rw [pair,he]
  exact congrArg Complex.ofReal (move h (Fin.append w.label u.label) (Fin.append w.color u.color)
    (distinct g.first (shift g.second a)) c).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
