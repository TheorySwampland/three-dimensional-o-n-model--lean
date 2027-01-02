module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Amount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Charge the real two-point floor with the unit of this specific pattern. Only this unit and the volume depend polynomially on the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base

open Filter Finset PowerSeries Reference WordJet
open Real (exp)
open scoped Classical Topology

variable {j K k i s h d n m : ℕ} {M D A₀ ε C₀ : ℝ}
open TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {T : ℕ → ℕ}
    {L : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {S : Finset Site} {x y : X} {a : Fin 2 → A → ℝ} {u : List Signal.Mark}
open Relay.Truncate
open Survey (Index)
variable [MeasurableSpace A] {q : Letters A}
    (hp : Baseline U s (-(j:ℤ)))
    (hq : ∀ S v, Selection.Path.origin (U (-(j:ℤ)) S v s) = entries q S v)
    (hm : 2 ≤ M) (hr : Profile.rootCost k ≤ M)
    (ha : ∀ i z, |a i z| ≤ M)
open Network Critical
variable {κ : Type} {F : Flow.Frame κ} {B : ℕ} {Z : ℝ}
    {V : X → X → (↥(box (j^2)) → A) → Direction}

theorem real_leg (hZ : 0 ≤ Z)
    (hf : Panel.RealLeg q a (Panel.distance F i j) (Z*(Panel.distance F i j)))
    (hp : Z * F.ends.unit.val * (Axis.scale F i j).val ≤ M) :
    Panel.RealLeg q a (Panel.distance F i j) M := by
  refine ⟨hf.1,hf.2.trans (le_trans ?_ hp)⟩
  rw [distance_val,mul_assoc Z]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le
    (mul_pos F.ends.unit.property (Axis.scale F i j).property).le) hZ

variable [MeasurableSingletonClass A]

include hq ha hm hr in
theorem leg
    (h₀ : ∀ S v, 0 < entries q S v) (hh : Homogeneous q) (hk : (k:ℝ)+1 ≤ M)
    (hj : 3 ≤ j) (hl : Panel.length F ≤ j)
    (hd : Panel.distance F i j ≤ radius B j) (u : Fin F.ends.count)
    (hs : sites j (marks F i j u) ⊆ box (radius B j))
    (he : ∀ S ⊆ box (radius B j), S.card ≤ j^10 →
      (table hp S x).price (Kernel.reveal id) k 2 ≤ M^2)
    (hf : Panel.RealLeg q a (Panel.distance F i j) M)
    (hv : Potential.Posterior.Envelope q k 2 M (V x y)) :
    testNorm k 1 (insertMarked a U s j (marks F i j u) V x y) ≤
      M^readPower k (Panel.length F) := by
  have h₁ := Panel.length_bound F i j u
  refine (amount hp hq hm hr ha h₀ hh hk ?_ (he _ hs (sites_card hj (h₁.trans hl))) hv).trans
    (pow_le_pow_right₀ (by linarith only [hm]) ?_)
  · intro r
    dsimp only
    rw [(Panel.support_marks F i j u r).2]
    exact ⟨he _ (Panel.axis_inside hd) (pair_card (by omega) _),hf⟩
  unfold readPower markPower
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₁)) _) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base
end
