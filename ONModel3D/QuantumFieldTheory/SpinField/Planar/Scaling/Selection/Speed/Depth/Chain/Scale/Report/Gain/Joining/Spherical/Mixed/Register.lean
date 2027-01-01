module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Widen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Arity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! All rear endpoints at the registered radius can be pulled back
to the source. This holds for every chain and every cut level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word Network

namespace Graph

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (g : Graph) (w : Atlas.Space) (b : Book κ) (L : Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (F : Frame κ)
local notation "σ" => form (kinds (g.place w))
local notation "p" => Tree.data (g.place w)

def target (j : Diagram.Chain (σ)) := pitch F ((p).2 j)

variable {g w F} {d : ℝ}

omit [Fintype κ] in
theorem span (h : Fit F) (hd : 16*(F.protect*F.period) ≤ d) :
    16*F.protect ≤ d ∧ 16*F.period ≤ d := by
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (zero_le_one.trans h.one) F.period_gt.le) (by norm_num)) hd
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left F.period_pos.le h.one) (by norm_num)) hd

omit [Fintype κ] in
theorem target_domain (hc : g.Clearance (d/2) F.ratio.val w)
    (hg : g.Internal d F.ratio.val) (h : Fit F) (hd : 16*(F.protect*F.period) ≤ d)
    (hw : ‖w‖ = 1) (j : Diagram.Chain (σ)) :
    usable w (g.patch w j) (g.target w F j) F.ratio ((σ).2.2 j) := by
  intro y hy
  refine hc.disc (g.index w (.inr j)) hg F.period_pos (span h hd).2 F.ratio_ge hw
    (by linarith only [(span h hd).1,h.protect]) _ ?_
  rw [← placed]
  let q := (p).2 j
  let n := (σ).2.2 j
  change QFTInfra.Foundation.radius (y-q.1) ≤ 4*F.period*(q.2.val*F.ratio.val^n)
  refine hy.trans ?_
  rw [mul_assoc 4,← mul_assoc F.period]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pitch_range F q).2
    (pow_nonneg F.ratio.property.le _)) (by norm_num)

omit [Fintype κ] in
theorem guard (hc : g.Clearance (d/2) F.ratio.val w)
    (hg : g.Internal d F.ratio.val) (h : Fit F) (hd : 16*(F.protect*F.period) ≤ d)
    (hw : ‖w‖ = 1) (j : Diagram.Chain (σ)) (i : ℕ) (hi : i < (σ).2.2 j+1) :
    Clear b w (g.patch w j) (Book.sphere F.ratio (g.target w F j) i) :=
  clear b _ _ F.ratio_ge (target_domain hc hg h hd hw j) i hi

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end

/-! Select a maximal terminal at period-lattice radii, at a cost
exponential only in the number of items and an arbitrarily
small exponential margin in the number of marks. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word Network

namespace Graph

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (g : Graph) (w : Atlas.Space) (b : Book κ) (L : Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (F : Frame κ)
local notation "σ" => form (kinds (g.place w))
local notation "p" => Tree.data (g.place w)

variable {g w F} {d : ℝ}
    (hc : g.Clearance (d/2) F.ratio.val w) (hg : g.Internal d F.ratio.val)
    (hd : 16*(F.protect*F.period) ≤ d) (h : Fit F) (hw : ‖w‖ = 1)
    (hp : g.Protected d F.ratio.val)
local notation "underAt" => Diagram.BranchInside F.protect F.ratio.val (p)

variable {E : Type} [SeminormedAddCommGroup E] (χ : J →+ E)
    (ha : g.Coherent w F)

include hc hg hd h hw hp ha

set_option maxHeartbeats 900000 in
theorem register {η : ℝ} (hη : 0 < η) :
    ∃ y : Diagram.Branch (σ) → Space J,
      (∀ i ∈ g.rootsAt w F, g.Converted w b L D F (g.target w F) i (y i)) ∧
      ‖χ (g.value w b L D F)‖ ≤ ((1+2/η)^g.word.1 * Real.exp (η*count g.word.2)) *
        ‖χ (L (∏ i ∈ g.rootsAt w F, y i))‖ := by
  obtain ⟨y,h₁,h₂⟩ := maximum b L D hc hg (span h hd).1 h hw hp χ ha
    (g.target w F) (guard b hc hg h hd hw)
  exact ⟨y,h₁,h₂.trans (mul_le_mul_of_nonneg_right (arity hη g.word) (norm_nonneg _))⟩

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
