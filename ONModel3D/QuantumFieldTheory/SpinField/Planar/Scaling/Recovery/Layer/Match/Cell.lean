module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pair

/-! A fine cell uses the same residual for every pair. At the
largest comparison wall its first response vanishes. At smaller
walls the uniform coefficient bound controls the residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Prediction (gap)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2

structure Cell (ν π : State) (x : Site) (l b q t : ℕ) (M P K : ℝ)
    (F : Fin 2 → Ω → ℝ) : Prop where
  test : VectorTest (move x (box l)) F
  zero : response betaChi (move x (box (t*l))) F = 0
  wall : ∀ u, q ≤ u → u ≤ t → ∃ μ : State,
    WallBound betaChi μ π (move x (box l)) (move x (box (u*l)))
      (K * leg ν (u*l) / leg ν l) (P * cost ν l (u*l)) ∧
    ∀ j, Size μ π (F j) (scale ν l b M)

namespace Cell

variable {ν π : State} {x y : Site} {l b q t u : ℕ} {α C M P K : ℝ}
    {F G : Fin 2 → Ω → ℝ}
    (h : Cell ν π x l b q t M P K F) (g : Cell ν π y l b q t M P K G)

include h in
theorem square (hq : q ≤ t) (j : Fin 2) :
    (∫ σ, F j σ ^ 2 ∂π.toMeasure) ≤ scale ν l b M := by
  obtain ⟨_,_,hs⟩ := h.wall t hq le_rfl
  exact (hs j).square (h.test.continuous j)

include h in
theorem inside (hu : 1 ≤ u) (j : Fin 2) :
    DependsOn (F j) (move x (box (u*l)) : Set Site) :=
  fun _ _ he => h.test.support j fun i hi =>
    he i (cube_inside x (Nat.le_mul_of_pos_left _ hu) hi)

include h in
theorem late (hq : q ≤ t) (j : Fin 2) :
    Updates betaChi (move x (box (t*l))) π ∧
    (∫ σ, Match.wall betaChi (move x (box (t*l))) (F j) σ ^ 2 ∂π.toMeasure) ≤
      6 * (P * cost ν l (t*l)) * scale ν l b M := by
  obtain ⟨μ,hw,hs⟩ := h.wall t hq le_rfl
  have he := prediction_error hw.outer hw.inner hw.region (h.test.continuous j) (h.test.support j)
    (continuous_signal _ _ _ _) hw.range (hs j).nonneg hw.nonneg (hs j).second (hs j).fourth hw.moment
  have hz := h.zero
  unfold response at hz
  refine ⟨hw.outer,?_⟩
  simpa only [h.test.toColors.linear hw.inner hw.invariant _ h.test.continuous h.test.support,
    hz,zero_mul,sub_zero] using he

include h g

theorem raw_pair (a : Growth ν α C) (hM : 0 ≤ M)
    (hl : 1 ≤ l) (hb : 1 ≤ b) (hq : q ≤ t) (j : Fin 2) :
    |∫ σ, F j σ * G j σ ∂π.toMeasure| ≤ M * C^2 * (b:ℝ)^2 := by
  have hh := scale_nonneg (l := l) (b := b) a hM
  exact (pair_bound (h.test.continuous j) (g.test.continuous j)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    ((h.square hq j).trans_eq (Real.sq_sqrt hh).symm)
    ((g.square hq j).trans_eq (Real.sq_sqrt hh).symm)).trans
    ((Real.mul_self_sqrt hh).trans_le (scale_bound a hM hl hb))

theorem near_pair (a : Growth ν α C) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hl : 1 ≤ l) (hu : 1 ≤ u) (hq : q ≤ u) (ht : u ≤ t) (hb : t ≤ b)
    (hd : 2*(u*l)+1 < gap x y) (j : Fin 2) :
    |∫ σ, F j σ * G j σ ∂π.toMeasure| ≤ nearCost M C P K * ((b:ℝ)/u)^2 := by
  obtain ⟨_,hw,hs⟩ := h.wall u hq ht
  obtain ⟨_,gw,gs⟩ := g.wall u hq ht
  exact (pair hd hw.outer gw.outer (h.test.continuous j) (g.test.continuous j)
    (h.inside hu j) (g.inside hu j) (hw.near h.test j (hs j))
    (gw.near g.test j (gs j))).trans (near_bound a hM hP hl hu (ht.trans hb))

theorem far_pair (a : Growth ν α C) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hl : 1 ≤ l) (ht : 1 ≤ t) (hq : q ≤ t) (hb : t ≤ b)
    (hd : 2*(t*l)+1 < gap x y) (j : Fin 2) :
    |∫ σ, F j σ * G j σ ∂π.toMeasure| ≤ farCost M C P * saving α b t := by
  obtain ⟨hu,hs⟩ := h.late hq j
  obtain ⟨hv,gt⟩ := g.late hq j
  exact (pair hd hu hv (h.test.continuous j) (g.test.continuous j)
    (h.inside ht j) (g.inside ht j) hs gt).trans (far_bound a hM hP hl ht hb)

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
