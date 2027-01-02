module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Pane
import Mathlib.Tactic.Abel

/-! Propagate a local hard-hole comparison through the entire root recursion. Each capped branch is tested only on its own side of the actual sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Network Network.Flow
open Network.Flow.Mark (Book Space word Leg)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open Letter.Period.Magnetic.Insertion.Chain (up down any_cut)
open Letter.Period.Magnetic.Insertion.Tree.Route.Remote (count_left count_right count_drop)
open Network.Flow.Room (Cut Proper)
open Finset Filter
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (L : Space J →ₗ[J] J) (K : Point 2 → Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (C : ℕ → Point 2 → Matrix κ κ J)
    {F : Network.Flow.Frame κ} (N : Tuning κ) (z : Spherical.Atlas.Space)
    {w : Family} {n : ℕ} {a : Fin w.1} {g : Sphere}
    (hf : Fit F) (he : F.ends = b.ends) (hp : Slot.Placement F (1/3))
    (c : ℕ → J)

local notation "t₀" => Clip.width F N
local notation "k₀" => (fun j y => sensor z (t₀ j) (t₀ j) y)
local notation "K₀" => (fun j y => test L K (t₀ j) (t₀ j) (c j) z y)
local notation "P₀" => (fun y => Chain.root b L (K y) D y 0 (F := F))
local notation "R₀" => (fun j y => Chain.root b L (K₀ j y) D y (C j y) (F := F))

open Weak (Approach)
open Letter.Period.Magnetic.Insertion.Chain (clamp)
variable {K₁ K₂ : ℕ → Point 2 → Space J →ₗ[J] J}
    (hK : ∀ w : Family, Proper F w → Plain w →
      VanishesOn (fun j y => K₁ j y (word J w) - K₂ j y (word J w)))

local notation "A₁" => (fun v j y => Chain.root b L (K₁ j y) D y (C j y) (F := F) v)
local notation "A₂" => (fun v j y => Chain.root b L (K₂ j y) D y (C j y) (F := F) v)
local notation "B" => (fun v => L (b.state L D F v))
local notation "R" => (fun v j y => A₁ v j y - A₂ v j y)
local notation "P" => Fin F.ends.count × Fin F.ends.count

include hf he hp hK

theorem sides_vanish (hw : Proper F w) : VanishesOn (R w) := by
  induction w using (measure (fun v : Family => count v.2)).wf.induction with
  | h w ih =>
    by_cases hv : Plain w
    · refine (hK w hw hv).congr (.of_forall fun j y => ?_)
      dsimp only
      rw [Chain.root_plain b L _ D y _ hf hv hw.legal,
        Chain.root_plain b L _ D y _ hf hv hw.legal]
    obtain ⟨i,g,hc⟩ := any_cut hf hw hv
    have hd := ih _ (count_drop hc) (hc.proper_drop hw.tuned)
    let S (p : P) (j : ℕ) (y : Point 2) := if hit y g then
      R (down F w g p.1) j y * B (up F w g p.2)
      else B (down F w g p.1) * R (up F w g p.2) j y
    have hs (p : P) : VanishesOn (S p) := by
      have h₁ := ih _ (count_left hc p.1) (hc.proper_left hw.tuned hf hp p.1)
      have h₂ := ih _ (count_right hc p.2) (hc.proper_right hw.tuned hf hp p.2)
      exact (h₁.right _).choose (h₂.left _) (Clip.half_measurable g false)
    have hx := VanishesOn.sum univ (fun p _ => (hs p).left (clamp F (Book.entry D) p))
    refine (hd.sub hx).congr (.of_forall fun j y => ?_)
    dsimp only [S]
    rw [Clip.split_root b L _ D (C j y) hf he hp hw hc,
      Clip.split_root b L _ D (C j y) hf he hp hw hc,sub_sub_sub_comm,
      ← sum_sub_distrib]
    refine congrArg (_ - ·) (sum_congr rfl fun p _ => ?_)
    cases hh : hit y g <;> simp only [Bool.false_eq_true,ite_false,ite_true,mul_sub,sub_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
