module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row

/-! In normalized detector coordinates the reference linear update
is neutral. The posterior annihilates every reading of zero mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row

open Reference Meet Meet.Posterior Meet.Coupling Meet.Resolvent Layer.Word

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {L : X →L[ℝ] X}

def neutral (h : ∀ x, L x = x) : Potential X X L (ContinuousLinearMap.id ℝ X) 1 1 where
  inject := 0
  reverse := 0
  past := 0
  future := 0
  forward := 0
  backward := 0
  neutral := ContinuousLinearMap.id ℝ X
  anchor := ContinuousLinearMap.id ℝ X
  split x := by simp
  propagate _ := rfl
  return_step _ := rfl
  right _ := rfl
  left x := h x
  stable := by rw [norm_zero]; exact (Real.exp_pos _).le
  unstable := by rw [norm_zero]; exact (Real.exp_pos _).le
  past_bound := by simp
  future_bound := by simp
  neutral_bound := ContinuousLinearMap.norm_id_le
  anchor_bound := ContinuousLinearMap.norm_id_le

theorem split (h : ∀ x, L x = x) : SplitRight (neutral h) where
  pin _ := rfl
  fixed x := (h x).symm
  forward _ := (map_zero L).symm
  backward _ := map_zero L
  jump _ := by simp [neutral]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {q : Letters A} (Q : Reading.Sample B q) (r : Row B X) (D D' : Detector A X)

/-- Both the present and next detector responses are the identity on
the stationary tangent space. -/
theorem equilibrium
    (h : ∀ x, B.cylinders.operator D (first r.terms x) = x)
    (h' : ∀ x, first (r.forward D') x = x) :
    Equilibrium Q D (neutral h') (r.posterior Q.law) (r.backward Q.law) Q.law := by
  refine ⟨split h',one_pos,r.forward_zero D',?_,r.transpose _,?_,?_,Q.law_one,?_,?_⟩
  · rw [baseline_apply,Q.law_one,one_smul]
  · change r.law Q.law 0 0 B.one • B.one = B.one
    rw [law_zero,Q.law_one,one_smul]
  · intro k v
    change r.law Q.law (k+1) v B.one • B.one = 0
    rw [law_succ,r.unit,zero_smul]
  · rw [restricted_zero _ _ Q.law_one,norm_zero]
    exact zero_lt_one
  rw [restricted_zero _ _ Q.law_one,feedback_eq _ _ Q.law_one]
  intro x d hd he
  change d = first r.terms x + 0 at hd
  rw [add_zero] at hd
  rwa [hd,h] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row
end
