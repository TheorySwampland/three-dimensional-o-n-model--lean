module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Ball
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two independent shell cutoffs fix the inner and outer radii. Protection of a legal family separates the inner balls, and enclosure keeps every one of them inside the central region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Region

open Filter MeasureTheory Network Network.Flow
open Network.Flow.Joint.Density
open QFTInfra.Foundation (Point radius)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {g : Sphere} {w : Flow.Family} {p : Hulled} {q : Rooted}
    {i j n K T : ℕ} {x y : Point 2}

set_option maxHeartbeats 1400000
set_option maxRecDepth 4200

def inner (F : Frame κ) (N : Tuning κ) (g : Sphere) (n : ℕ) :=
  F.pit N g * (F.ratio.val^n)⁻¹

def outer (F : Frame κ) (N : Tuning κ) (g : Sphere) (n : ℕ) :=
  g.2.val * F.period^N.hollow * F.ratio.val^n

theorem inner_zero (F : Frame κ) (N : Tuning κ) (g : Sphere) :
    inner F N g 0 = F.pit N g := by simp [inner]

theorem outer_zero (F : Frame κ) (N : Tuning κ) (g : Sphere) :
    outer F N g 0 = g.2.val * F.period^N.hollow := by simp [outer]

theorem pit_pos (F : Frame κ) (N : Tuning κ) (g : Sphere) : 0 < F.pit N g :=
  mul_pos (F.finer _).property g.2.property

theorem inner_pos (F : Frame κ) (N : Tuning κ) (g : Sphere) (n : ℕ) :
    0 < inner F N g n :=
  mul_pos (pit_pos F N g) (inv_pos.mpr (pow_pos F.ratio.property _))

theorem outer_pos (F : Frame κ) (N : Tuning κ) (g : Sphere) (n : ℕ) :
    0 < outer F N g n :=
  mul_pos (mul_pos g.2.property (pow_pos F.period_pos _)) (pow_pos F.ratio.property _)

theorem inner_anti (F : Frame κ) (N : Tuning κ) (g : Sphere) :
    Antitone (inner F N g) := fun _ _ h =>
  mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (pow_pos F.ratio.property _) (pow_pos F.ratio.property _)).mpr
      (pow_le_pow_right₀ F.ratio_ge h)) (pit_pos F N g).le

theorem outer_mono (F : Frame κ) (N : Tuning κ) (g : Sphere) :
    Monotone (outer F N g) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ F.ratio_ge h)
    (mul_pos g.2.property (pow_pos F.period_pos _)).le

theorem tip_eq (hi : i ∈ pointSet w) :
    slot w (Nat.pair i 0) = w.2 ⟨i,(indexed.mp hi).1⟩ :=
  Room.slot_eq w ⟨i,(indexed.mp hi).1⟩ 0

theorem pit_le (h : Fit F) (N : Tuning κ) (a : Item) :
    F.pit N (a.center,a.scaleOf) ≤ F.protect * a.last F.ratio.val :=
  mul_le_mul ((F.finer_le _).trans h.one)
    (a.first_le F.ratio_ge) a.first_pos.le h.pos.le

theorem no_inner (hf : Fit F) {a b : Item} (hb : b.marks = 0) :
    ¬ Within F.protect F.ratio.val a b := by
  have he : b.hole F.protect = 0 := by
    cases b with
    | inl _ => rfl
    | inr _ => exact (Nat.succ_ne_zero _ hb).elim
  intro h
  rw [Within,he] at h
  exact h.not_ge (add_nonneg (Mobius.radius_nonneg _)
    (mul_nonneg hf.pos.le (a.last_pos F.ratio_ge).le))

theorem pit_separate (hf : Fit F) (h : Room.Proper F w)
    (hi : i ∈ pointSet w) (hj : j ∈ pointSet w) (hn : i ≠ j) (N : Tuning κ) :
    F.pit N (tipAt w i).2.1 + F.pit N (tipAt w j).2.1 <
      radius ((tipAt w i).2.1.1 - (tipAt w j).2.1.1) := by
  let a := slot w (Nat.pair i 0)
  let b := slot w (Nat.pair j 0)
  have hab : Free F.protect F.ratio.val a b := by
    unfold a b
    rw [tip_eq hi,tip_eq hj]
    exact h.legal (fun e => hn (congrArg Fin.val e))
  exact (add_le_add (pit_le hf N a) (pit_le hf N b)).trans_lt
    (hab.resolve_right (not_or.mpr ⟨no_inner hf (indexed.mp hj).2,
      no_inner hf (indexed.mp hi).2⟩))

theorem pit_inside (hf : Fit F) (h : Room.Enclosure F w g) (hi : i ∈ pointSet w)
    (N : Tuning κ) : radius ((tipAt w i).2.1.1 - g.1) + F.pit N (tipAt w i).2.1 <
      outer F N g 0 := by
  let a := slot w (Nat.pair i 0)
  have hin : Room.Inside F.protect F.ratio.val g a := by
    unfold a
    rw [tip_eq hi]
    exact h.inside _
  rw [outer_zero]
  exact ((add_le_add le_rfl (pit_le hf N a)).trans_lt hin).trans_le
    ((div_le_self g.2.property.le hf.one).trans
      (le_mul_of_one_le_right g.2.property.le (one_le_pow₀ F.period_gt.le)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Region
end
