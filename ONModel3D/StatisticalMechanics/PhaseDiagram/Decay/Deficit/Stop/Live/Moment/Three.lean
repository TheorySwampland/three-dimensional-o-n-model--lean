module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Moment.Input

/-! The third change improves first. Only the unmarked rows need to be small
pointwise. The two marked drifts use the provisional estimates in moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.ActiveFamily

open Matrix Finset Schatten Endpoint

variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] {T : Schatten.Tree Ω}
  {K m : ℕ} {site : Fin K → V}
  {G : ActiveFamily T site m} {p a u : ℝ} {I : V → Prop} {s : V → ℕ}

theorem phase [Nonempty Ω] (G : ActiveFamily T site m) (t : Fin m) :
    Active site G.step G.start (fun x => G.start x t) :=
  (G.law.observed (Classical.arbitrary Ω)).sweep.active G.label G.count t

theorem moment_majorant {X Y : Ω → ℝ} (hp : 1 ≤ p) (hX : ∀ ω, 0 ≤ X ω)
    (h : ∀ ω, X ω ≤ Y ω) : T.moment p X ≤ T.moment p Y :=
  Schatten.Tree.moment_mono (zero_le_one.trans hp) fun ω =>
    (abs_of_nonneg (hX ω)).le.trans ((h ω).trans (le_abs_self _))

theorem Input.third_change (H : G.Input p I a u) (hs : Active site G.step G.start s)
    {d : ℝ} (hd : T.moment p (fun ω => norm 2 (keep (fun x _ => I x)
      ((G.F ω).noiseThree s))) ≤ d * u) :
    T.moment p (fun ω => changeThree (G.F ω) s I) ≤ (d + 45) * u := by
  have h₁ := moment_majorant (T := T) H.positive
    (X := fun ω => changeThree (G.F ω) s I) (fun _ => norm_nonneg 2 _)
    (fun ω => (H.short hs ω).three H.small I)
  refine h₁.trans ((T.moment_add_le H.positive _ _).trans ?_)
  refine (add_le_add (T.moment_add_le H.positive _ _) le_rfl).trans ?_
  have hp : 0 < p := zero_lt_one.trans_le H.positive
  rw [T.moment_smul hp 3,T.moment_smul hp 2]
  norm_num
  linarith only [hd,H.first_row hs,H.second_row hs]

theorem exists_three (r : ℕ) (hr : 1 ≤ r) : ∃ C, 0 ≤ C ∧
    ∀ {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Nonempty Ω] {T : Schatten.Tree Ω}
      {K m : ℕ} {site : Fin K → V} {G : ActiveFamily T site m} {a u : ℝ} {I : V → Prop},
      G.Input (4*r) I a u →
      (∀ {s}, Active site G.step G.start s →
        T.moment (4*r) (fun ω => changeThree (G.F ω) s I) ≤ C * u) ∧
      T.moment (4*r) (fun ω => gapThree (G.F ω) G.start I) ≤ C * u := by
  obtain ⟨d,hd,h⟩ := three_moment r hr (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨d+45,by positivity,fun {Ω V} _ _ _ _ {T K m site G a u I} H => ?_⟩
  have hb {s} (hs : Active site G.step G.start s) :
      T.moment (4*r) (fun ω => changeThree (G.F ω) s I) ≤ (d+45) * u := by
    refine H.third_change hs ?_
    exact (h G.regular G.noise s I G.law.strength (G.law.known_three _)).trans
      (mul_le_mul_of_nonneg_left (H.four hs) hd)
  have hu := H.bound
  exact ⟨hb,moment_root_le T hr (X := fun t ω => changeThree (G.F ω)
    (fun x => G.start x t) I) (by positivity) (fun t => hb (G.phase t))⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.ActiveFamily
end
