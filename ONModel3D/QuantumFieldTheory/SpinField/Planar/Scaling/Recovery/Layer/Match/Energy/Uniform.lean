module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One radius ratio makes the mean square density error small
for every local graph with room around the wall. The reference law
and the response vector are the same for all these graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Prediction (surround)
open Collar (localLaw expansion predictionFactor)
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos axial_antitone)

variable {ν μ π : State} {E b e α C A B K : ℝ} {Y D : Finset Site}

theorem WallBound.weaken (h : WallBound betaChi μ π Y D b e) (he : e ≤ E) :
    WallBound betaChi μ π Y D b E :=
  ⟨h.outer,h.inner,h.region,h.invariant,h.wire_le,h.small,h.bounded,h.nonneg.trans he,
    h.moment.trans (pow_le_pow_left₀ h.nonneg he 2)⟩

private theorem eventually_cost (g : Growth ν α C) (hE : 0 < E)
    {P : ℝ} (hP : 0 ≤ P) :
    ∀ᶠ u : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → P * cost ν l (u*l) ≤ E := by
  have ht := (tendsto_rpow_atTop g.pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop (P*C^2/E)] with u hu he l hl
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hd := Nat.le_mul_of_pos_left l hu
  have hc := cost_gain g hl hd
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ hl'.ne'] at hc
  have ha : axial ν (u*l) / axial ν l ≤ 1 :=
    (div_le_one (axial_pos g.free l)).mpr (axial_antitone g.free hd)
  have h := hc.trans (mul_le_of_le_one_left (sq_nonneg _) ha)
  have ht' : 1 ≤ (u:ℝ)^α := Real.one_le_rpow (by exact_mod_cast hu) g.pos.le
  refine (mul_le_mul_of_nonneg_left h hP).trans ?_
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  change P*C^2/E ≤ (u:ℝ)^α at he
  rw [div_le_iff₀ hE] at he
  exact he.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left
    (by nlinarith only [ht']) hE.le))

theorem uniform (r : Rates ν K A B) (g : Growth ν α C) (ht : Current.BoundedTwist)
    (hE : 0 < E) :
    ∀ᶠ u : ℕ in atTop, ∀ {l : ℕ} {x : Site} {π : State}, 1 ≤ l →
      FreeExterior π (move x (box (128*(u*l)))) →
      WallBound betaChi (localLaw x (u*l)) π (move x (box l)) (move x (box (u*l)))
        (K * leg ν (u*l) / leg ν l) E := by
  obtain ⟨M,hm,hd⟩ := Collar.local_domination ht
  have hK := zero_le_one.trans r.constant
  have hC := g.constant_pos
  have hM := zero_le_one.trans hm
  have hA := r.even.nonneg.1
  have hB := r.even.nonneg.2
  let P := price (M*(A*C^3)) (M*predictionFactor C B K (expansion C K)) C K
  have hp : 0 ≤ P := factor_nonneg (by positivity)
    (by unfold predictionFactor; positivity) hK
  filter_upwards [eventually_cost g hE hp,eventually_ge_atTop (threshold C K)]
    with u hu hw l x π hl hπ
  obtain ⟨hs,hf⟩ := wide hl hw
  have hv := Nat.le_mul_of_pos_left l (Collar.expansion_pos g.constant r.constant)
  have hld : l ≤ u*l := by omega
  have hi : FreeReference ν (localLaw x (u*l)) (move x (box (u*l))) :=
    FreeReference.local_box g.free x (hl.trans hld)
  have h₂ := r.harmonic x l _ hl hld
  have ho := hπ.region ((surround x (u*l)).trans (cube_inside x (by omega)))
  have ha := even_local g r.constant r.magnetic h₂ r.even hl hf hs
  have he := even_change hld hl (hd π x _ (hl.trans hld) hπ) hm ha
  exact (of_rates g hl hld hi (ho _ le_rfl) hK hf (r.magnetic x l _ hl hld) h₂ he).weaken
    (hu _ hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
