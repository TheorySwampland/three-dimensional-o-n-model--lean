module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! Cell selection for four great circles. Straight supports are
included in the same partition as curved ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn

open Real Set Pivot Pivot.Curve Metric

variable {c : Fin 4 → Curve} {r : ℝ}

theorem divide (h : ∀ i, Turn.Support (c i) r) :
    ∃ J : Finset ℝ, J.card ≤ 12 ∧ junctions c r J := by
  classical
  choose f hf he using fun p : Fin 4 × Fin 4 => (h p.1).marks (h p.2)
  let K := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)
  have hk : K.card = 6 := by decide
  refine ⟨K.biUnion f,(Finset.card_biUnion_le_card_mul K f 2 (fun i _ => hf i)).trans
    (by rw [hk]),?_⟩
  intro i j x hx hn hm
  rw [Finset.mem_biUnion]
  rcases lt_trichotomy i j with hi|hi|hi
  · exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
      (he (i,j) x hx hm).resolve_left hn⟩
  · exact (hn (congrArg c hi)).elim
  exact ⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
    (he (j,i) x hx hm.symm).resolve_left (Ne.symm hn)⟩

variable {J : Finset ℝ} {I : Set ℝ}

theorem nested (hj : junctions c r J) (hI : Cell I r J)
    (h : ∀ i, Turn.Support (c i) r) (i j : Fin 4) :
    (∀ z : ℂ, z.re ∈ I → |z.im| ≤ 2*r → z ∈ (c i).lower → z ∈ (c j).lower) ∨
    (∀ z : ℂ, z.re ∈ I → |z.im| ≤ 2*r → z ∈ (c j).lower → z ∈ (c i).lower) := by
  have hi (a b : Fin 4) (he : ∀ x ∈ I, (c a).height x ≤ (c b).height x)
      (z : ℂ) (hx : z.re ∈ I) (hy : |z.im| ≤ 2*r) : z ∈ (c a).lower → z ∈ (c b).lower := by
    rw [(h a).iff_height (hI.1 _ hx).1 hy,(h b).iff_height (hI.1 _ hx).1 hy]
    exact fun hz => hz.trans_le (he _ hx)
  exact (hj.ordered hI i j).imp (hi i j) (hi j i)

variable {A D : Set ℂ} {z w : ℂ}

theorem select_side (p : Curve.Pattern c D) (h : ∀ i, Turn.Support (c i) r)
    (hj : junctions c r J) (hI : Cell I r J) :
    ∃ i : Fin 4, ∀ z : ℂ, z.re ∈ I → |z.im| ≤ 2*r → (z ∈ D ↔ z ∈ (c i).lower) := by
  induction p with
  | leaf i => exact ⟨i,fun _ _ _ => Iff.rfl⟩
  | sup _ _ ih ik =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj'⟩ := ik
    rcases nested hj hI h i j with hh|hh
    · refine ⟨j,fun z hx hy => ?_⟩
      rw [mem_union,hi z hx hy,hj' z hx hy]
      exact ⟨fun h => h.elim (hh z hx hy) id,Or.inr⟩
    refine ⟨i,fun z hx hy => ?_⟩
    rw [mem_union,hi z hx hy,hj' z hx hy]
    exact ⟨fun h => h.elim id (hh z hx hy),Or.inl⟩
  | @inf A B _ _ ih ik =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj'⟩ := ik
    rcases nested hj hI h i j with hh|hh
    · refine ⟨i,fun z hx hy => ?_⟩
      rw [mem_inter_iff,hi z hx hy,hj' z hx hy]
      exact and_iff_left_of_imp (hh z hx hy)
    refine ⟨j,fun z hx hy => ?_⟩
    rw [mem_inter_iff,hi z hx hy,hj' z hx hy]
    exact and_iff_right_of_imp (hh z hx hy)

theorem slope (p : Curve.Pattern c D) (h : ∀ i, Turn.Support (c i) r)
    (hz : z ∈ D) (hw : w ∉ D) (hz' : ‖z‖ < 2*r) (hw' : ‖w‖ < 2*r) :
    10^16*(z.im-w.im) ≤ ‖z-w‖ := by
  obtain ⟨i,hi,hj⟩ := p.distinguish hz hw
  change 0 < (c i).q*‖z‖^2 + (c i).p*z.re + (c i).u - z.im at hi
  change ¬ 0 < (c i).q*‖w‖^2 + (c i).p*w.re + (c i).u - w.im at hj
  have hh := mul_le_mul (h i).tilt (Complex.abs_re_le_norm (z-w)) (abs_nonneg _) (by norm_num)
  rw [← abs_mul,Complex.sub_re] at hh
  have hm := mul_le_mul (h i).curvature (abs_norm_sub_norm_le z w) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  have hm' := mul_le_mul (abs_le.mp hm).2
    (show ‖z‖+‖w‖ ≤ 4/10^22 by linarith only [hz',hw',(h i).scale.2])
    (by positivity) (by positivity)
  linarith only [hi,le_of_not_gt hj,hm',(abs_le.mp hh).2,norm_nonneg (z-w)]

theorem high_low (p : Curve.Pattern c A) (h : ∀ i, Turn.Support (c i) r)
    (hn : (0:ℂ) ∉ A) (hc : (0:ℂ) ∈ closure A) :
    (∀ z ∈ A, ‖z‖ < 2*r → 10^16*z.im ≤ ‖z‖) ∧
    (∀ z ∉ A, ‖z‖ < 2*r → -‖z‖ ≤ 10^16*z.im) := by
  have hr : 0 < 2*r := mul_pos two_pos (h 0).scale.1
  constructor
  · intro z hz hu
    simpa only [Complex.zero_im,sub_zero] using
      slope p h hz hn hu (by rwa [norm_zero])
  intro z hz hu
  have hh : (0:ℂ) ∈ closure (ball 0 (2*r) ∩ A) :=
    isOpen_ball.inter_closure ⟨mem_ball_self hr,hc⟩
  have hi : 10^16*((0:ℂ).im-z.im) ≤ ‖(0:ℂ)-z‖ :=
    closure_minimal
      (show ball 0 (2*r) ∩ A ⊆ {x : ℂ | 10^16*(x.im-z.im) ≤ ‖x-z‖} from
        fun x hx => slope p h hx.2 hz (mem_ball_zero_iff.mp hx.1) hu)
      (isClosed_le (by fun_prop) (by fun_prop)) hh
  rw [Complex.zero_im,zero_sub,zero_sub,norm_neg] at hi
  linarith only [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
