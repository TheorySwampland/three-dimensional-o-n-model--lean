module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Halo
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The measured point and annular insertion are priced in the original diagram weight. Two applications of the existing charge bound pay for both changes of weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Rooted Hulled)
open Time (Fits Enclosed Margin height rootHeight extent)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {z : Rooted}
    {j : ℕ} {y : Point 2} {δ : ℝ}

open Flow.Room (Charge Ample Region ClearAt)

variable {K c : ℝ} {v w : Flow.Family} (α : Wide)

theorem charge (h : Charge F K c v w) :
    |c| * F.diagram.level α v ≤ K * F.diagram.level α w := by
  have hh : Flow.Weight.Pays
      (F.diagram.pull (fun _ : Unit => v) measurable_const)
      (F.diagram.pull (fun _ : Unit => w) measurable_const)
      (fun _ => c) K () := h
  exact hh.level α

def region (F : Frame κ) (N : Tuning κ) (z : Rooted) (j : ℕ) :=
  {y | ((z,j),y) ∈ F.shells N}

theorem present (F : Frame κ) (N : Tuning κ) (z : Rooted) (j : ℕ) :
    (F.husk N (z,j)).1 ≠ 0 := by
  change z.1.1 + ((Flow.ring (F.sink j (F.core N z.2.1)) j).1 + 1) ≠ 0
  omega

def price (F : Frame κ) (N : Tuning κ) (α : Wide) (δ : ℝ) (z : Rooted) :=
  expense F N δ z * F.bound^2 * F.diagram.level α (Flow.Frame.rooted z)

theorem price_nonneg (F : Frame κ) (N : Tuning κ) (α : Wide) (δ : ℝ) (z : Rooted) :
    0 ≤ price F N α δ z :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (F.diagram.level_pos _ _).le

theorem weight_le (a : Ample F N F.bound) (hf : Flow.Fit F)
    (hp : Flow.Slot.Placement F (1/3)) (hc : ClearAt F z.1 z.2.1)
    (hd : Margin F δ) (hy : y ∈ region F N z j) :
    let p := hull F N z j y
    |F.puff j| * exp (δ * extent F p) * F.diagram.level α (Flow.pad p.1 p.2) ≤
      price F N α δ z * (3/2)^j := by
  have ht := a.halo hf hp hc z.2.2 j
  have h₁ := charge α (ht.price (present F N z j) y hy)
  rw [abs_one,one_mul] at h₁
  have h₂ := charge α (a.husk_price z.1 z.2.1 z.2.2 j)
  have h₃ := expense_le hd hy
  have hn := F.bound_nonneg
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)) h₁
    (F.diagram.level_pos _ _).le (by unfold expense; positivity)).trans ?_
  calc
    _ = (expense F N δ z * (3/2)^j * F.bound) *
        (|F.puff j| * F.diagram.level α (F.husk N (z,j))) := by ring
    _ ≤ (expense F N δ z * (3/2)^j * F.bound) *
        (F.bound * F.diagram.level α (Flow.Frame.rooted z)) :=
      mul_le_mul_of_nonneg_left h₂ (by unfold expense; positivity)
    _ = _ := by unfold price; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
