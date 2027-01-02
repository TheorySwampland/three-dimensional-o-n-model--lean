module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The reference axes of every marked word coincide. Their common pair distance lies in the actual measured range and their volume costs one fixed power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1850000
set_option maxRecDepth 4096

open Filter Finset Asymptotics WordJet PowerSeries Critical Reference
open Meet (PositiveScale depth window)
open Meet.Weight (Room)
open TreeJet (Baseline Consistent Production late late_high)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Relay.Positive (Range divisor)
open Lag.Recenter (room room_positive included)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {mark : Fin 2 → A → ℝ}
    {m D : ℕ} {g : Filter ℕ} {w : ℕ → ℝ} {N : ℕ → ℕ} {δ : ℕ → X}

variable {σ : Type*} {f : Filter σ} {s j t n : σ → ℕ}
    {a : σ → ℝ} {x y : σ → X}

open Network
open Lag (mesh marks volume)
open Lag.Panel (support_marks)
variable {ι : Type} (F : Network.Flow.Frame ι) {i : σ → ℕ}

theorem axes (hm : 1 < width m) (hF : F.period = (width m:ℝ))
    (h₀ : F.ends.unit.val ≤ 1) :
    ∀ᶠ j : ℕ in atTop, ∀ i, 4*i ≤ j → Range m j (Lag.Panel.distance F i j) := by
  filter_upwards [Relay.Positive.ranges hm h₀] with j hj i hi
  let r : Spacing := ⟨(Lag.mesh F i j).val⁻¹,inv_pos.mpr (Lag.mesh F i j).property⟩
  have hr : r.val = (width m:ℝ)^j / (width m:ℝ)^i := by
    change (F.period ^ i / F.period ^ j)⁻¹ = _
    rw [inv_div,hF]
  rw [Lag.Panel.distance,div_eq_mul_inv]
  exact (hj r (Relay.Positive.scale hm hi hr)).1

theorem normalize (mark : Fin 2 → A → ℝ)
    (U : ℤ → Reference.Expansion ℕ A X) (s j i : ℕ) (k : Fin F.ends.count) (x : X) :
    Lag.normalize mark U s j (marks F i j k) x =
      divisor mark U s (-(j:ℤ)) x (Lag.Panel.distance F i j) ^ (F.ends.outer k).size := by
  unfold Lag.normalize
  suffices (∏ _ : Survey.Index (marks F i j k),
      divisor mark U s (-(j:ℤ)) x (Lag.Panel.distance F i j)) =
      divisor mark U s (-(j:ℤ)) x (Lag.Panel.distance F i j) ^ (F.ends.outer k).size by
    refine Eq.trans (prod_congr rfl fun a _ => ?_) this
    rw [(support_marks F i j k a).2]
    rfl
  rw [prod_const,card_univ,Fintype.card_fin]
  exact congrArg (_ ^ ·) List.length_ofFn

theorem volume_cost (ha : PositiveScale f a)
    (hj : ∀ᶠ u in f, (j u:ℝ) ≤ D*window a u) :
    ∃ P, (fun u => volume F (i u) (j u)) =O[f] debit a P := by
  obtain ⟨P,hP⟩ := budget ha hj (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
    (Real.log_pos F.period_gt).le)
  refine ⟨P,IsBigO.of_norm_eventuallyLE ?_⟩
  filter_upwards [hP] with u hu
  rw [Real.norm_eq_abs]
  refine (Lag.Panel.volume_upper F _ _).trans (le_trans ?_ hu)
  rw [← Real.exp_log F.period_pos,← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul,Real.log_exp,Real.exp_le_exp]
  exact le_of_eq (by push_cast; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
