module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Parallel

/-! Repricing retains the ordered word, relative scales, and sign of each contact replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

variable {G : Frame κ} {d : ℕ}

def move (h : G.ends = F.ends) : End G → End F
  | .inl c => .inl c
  | .inr i => .inr (Fin.cast (congrArg Ends.count h) i)

def moveEquiv (h : G.ends = F.ends) : End G ≃ End F where
  toFun := move h
  invFun := move h.symm
  left_inv b := by cases b <;> simp [move]
  right_inv b := by cases b <;> simp [move]

theorem sign_move (h : G.ends = F.ends) (b : End G) : sign (move h b) = sign b := by
  cases b <;> rfl

theorem scalar_move (hp : G.period = F.period) (hl : G.long = F.long) (he : G.ends = F.ends)
    (b : End G) (j : Fin d) (z : Table.Map (Index d)) (n : ℕ) (x : Rooted) :
    scalar b j z n x = scalar (move he b) j z n x := by
  simp only [scalar,sign_move,Frame.ratio,hp,hl]

theorem output_move (hp : G.period = F.period) (hl : G.long = F.long) (he : G.ends = F.ends)
    (b : End G) (n : ℕ) (x : Rooted) :
    output G T b n x = output F T (move he b) n x := by
  cases F
  cases G
  dsimp only at hp hl he
  subst_vars
  cases b <;> rfl

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
