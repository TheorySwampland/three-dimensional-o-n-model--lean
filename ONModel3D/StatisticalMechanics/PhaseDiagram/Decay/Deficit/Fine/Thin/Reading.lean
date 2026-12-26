module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Descent

/-! Budget for a one-slot reading. The required cancellation order of the row is independent of the moment q. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

open Table.Smooth (box)

def costAt (q t : ℕ) := billAt t (factor q t) (t*(2*q)-(t+1))

theorem costAt_pos (q t : ℕ) : 0 < costAt q t := billAt_pos (factor_pos _ _) _ _

theorem response (h : Threshold.BoundaryState β ν)
    (hz : Dual ν.toMeasure q Z) (hZ : Measurable[past N p] Z)
    (hb : 0 < B) (h₁ : Basic i j ν R w q B) (h₂ : Basic i j ν R w (2*q) B)
    (hw : 8 ≤ w) (hx : p + w ≤ x 0) (ht : 1 ≤ t) :
    Estimate (fun z => ∫ σ, Z σ * field i j ν R (x+z) σ ∂ν.toMeasure)
      w (t+1) t (costAt q t * B) := by
  let a := x 0 - (w:ℤ)/2
  have ha : a ≤ x 0 := by unfold a; omega
  have ha' : a+(w:ℤ)/4 ≤ x 0 := by unfold a; omega
  have ha'' : x 0 ≤ a+2*w := by unfold a; omega
  have hp : 2*p + w ≤ 2*a := by unfold a; omega
  obtain ⟨F,hf,hm,he⟩ := plane h i j R ha
  have hr := (Current.signed h).1
  have hq := hz.order
  have hF := h₁.forecast hq ha' ha'' he
  have hl : LocalBound (pair ν Z F) w B := by
    intro s _ z _
    exact pair_le hz (move_tame hr hf z) hb.le ((move_moment hr hf z q).trans_le hF)
  have hh := high hr hz hZ hf hm hb (h₂.forecast (by omega) ha' ha'' he) (by omega) hp ht
  have hK : t+1 ≤ t*(2*q) := by
    have := Nat.mul_le_mul_left t (by omega : 2 ≤ 2*q)
    omega
  have hd := descend (n := t*(2*q)-(t+1)) (factor_pos q t) hb.le hl (Nat.lt_succ_self t)
    (by rwa [Nat.add_sub_of_le hK])
  intro s hs hs' m γ hc
  refine le_trans (le_of_eq ?_) (hd s hs hs' m γ hc)
  refine congrArg abs (sum_congr rfl fun z hz' => congrArg (γ z * ·) (slide hr he hz.tame hZ ?_))
  have hh := abs_le.mp (Model.mem_box.mp hz' 0)
  omega

theorem row (h : Threshold.BoundaryState β ν)
    (hz : Dual ν.toMeasure q Z) (hZ : Measurable[past N p] Z)
    (hb : 0 < B) (h₁ : Basic i j ν R w q B) (h₂ : Basic i j ν R w (2*q) B)
    (hx : p + w ≤ x 0) (ht : 1 ≤ t) (hk : t+1 ≤ k) (hh : High o d k b H) (hd : 8*d ≤ w) :
    |∑ y ∈ cell o d x, H x y * ∫ σ, Z σ * field i j ν R y σ ∂ν.toMeasure| ≤
      (1+b) * (costAt q t * B) * ((d:ℝ)/w)^t := by
  have hw := hh.side
  have hc := hh.cancels x
  have ha := response h hz hZ hb h₁ h₂ (by omega) hx ht d hw hd (1+b)
    (fun z => H x (x+z)) ⟨hc.mass,fun P hP => hc.moment P (hP.trans_le hk)⟩
  have he := hh.toLocal.sum_offset x (fun z => ∫ σ, Z σ * field i j ν R (x+z) σ ∂ν.toMeasure)
  simp only [add_sub_cancel] at he
  rw [← he]
  exact ha

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end
