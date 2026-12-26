module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Moment.Three

/-! The two marked square functions for the pair and the square function
of its remainder are charged to the improved triple change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.ActiveFamily

open Matrix Finset Schatten Endpoint

variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] {T : Schatten.Tree Ω}
  {K m : ℕ} {site : Fin K → V}
  {G : ActiveFamily T site m} {p a u : ℝ} {I : V → Prop} {s : V → ℕ}

variable {D : ℝ}

theorem Input.square (H : G.Input p I a u) (hs : Active site G.step G.start s)
    (hd : T.moment p (fun ω => gapThree (G.F ω) G.start I) ≤ D * u) :
    T.moment p (fun ω => norm 4 (keep (fun _ y => I y) (rowsTwo (G.F ω) s)) +
      norm 4 (keep (fun b _ => I b.2) (rowsTwo (G.F ω) s))) ≤ (8*D+10) * u := by
  have h : ∀ ω, norm 4 (keep (fun _ y => I y) (rowsTwo (G.F ω) s)) +
      norm 4 (keep (fun b _ => I b.2) (rowsTwo (G.F ω) s)) ≤
      8 * gapThree (G.F ω) G.start I + 2 * G.err₂ I ω + 8 * u := by
    intro ω
    refine (hs.square (G.law.observed ω) (G.law.symmetric ω) (G.law.drift ω) I).trans ?_
    have hq := mul_le_mul (root_gain_le G.small) (add_le_add le_rfl (H.three ω))
      (add_nonneg (show 0 ≤ gapThree (G.F ω) G.start I from root_nonneg _) (startThree_nonneg I))
      (show (0:ℝ) ≤ 4 by norm_num)
    unfold err₂
    linarith only [hq]
  have hu := H.bound
  have h₁ := moment_four (T := T) H.positive (a := 8) (b := 2) (c := 0) (d := 0)
    (e := 8 * u) (Y := fun ω => gapThree (G.F ω) G.start I) (Z := G.err₂ I)
    (W := fun _ => 0) (U := fun _ => 0)
    (X := fun ω => norm 4 (keep (fun _ y => I y) (rowsTwo (G.F ω) s)) +
      norm 4 (keep (fun b _ => I b.2) (rowsTwo (G.F ω) s)))
    (by norm_num) zero_le_two le_rfl le_rfl (by positivity)
    (fun _ => add_nonneg (norm_nonneg 4 _) (norm_nonneg 4 _)) (fun ω => by simpa using h ω)
  linarith only [h₁,hd,H.second]

theorem Input.rest_rows (H : G.Input p I a u) (hs : Active site G.step G.start s)
    (hd : T.moment p (fun ω => gapThree (G.F ω) G.start I) ≤ D * u) :
    T.moment p (fun ω => norm 2 (noiseRows (G.F ω).θ fun k => keep (fun _ y => I y)
      (coefRest (G.F ω) (G.γ ω) site s k))) ≤ (2*D+1) * u := by
  have h₁ : √G.l ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [G.small]⟩
  refine (moment_majorant H.positive (fun _ => norm_nonneg 2 _)
    (Y := fun ω => 2 * gapThree (G.F ω) G.start I + G.err₂ I ω) ?_).trans ?_
  · intro ω
    have h := hs.rest (G.law.observed ω) (G.law.symmetric ω) I
    rw [← (show site = (fun k => (G.step.symm k).1) from funext G.read)] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right h₁ (root_nonneg _)) le_rfl)
  · refine (T.moment_add_le H.positive _ _).trans ?_
    rw [T.moment_smul (zero_lt_one.trans_le H.positive), abs_of_nonneg zero_le_two]
    linarith only [hd,H.second]

theorem Input.second_change (H : G.Input p I a u) (hs : Active site G.step G.start s)
    {d : ℝ} (hd : T.moment p (fun ω => norm 4 (keep (fun _ y => I y)
      ((G.F ω).noiseTwo s))) ≤ d * u) :
    T.moment p (fun ω => changeTwo (G.F ω) s I) ≤ (d+9) * u := by
  refine (moment_majorant H.positive (fun _ => norm_nonneg 4 _)
    (fun ω => (H.short hs ω).two I)).trans ((T.moment_add_le H.positive _ _).trans ?_)
  linarith only [hd,H.first_row hs]

theorem Input.rest_change (H : G.Input p I a u) (hs : Active site G.step G.start s)
    {d : ℝ} (hd : T.moment p (fun ω => norm 2 (∑ k, (G.F ω).θ k •
      keep (fun _ y => I y) (coefRest (G.F ω) (G.γ ω) site s k))) ≤ d * u) :
    T.moment p (fun ω => changeRest (G.F ω) (G.γ ω) site s I) ≤ (d+9) * u := by
  refine (moment_majorant H.positive (fun _ => norm_nonneg 2 _)
    (fun ω => (H.short hs ω).rest (G.γ ω) site I)).trans
    ((T.moment_add_le H.positive _ _).trans ?_)
  linarith only [hd,H.first_row hs]

theorem known_rest (G : ActiveFamily T site m) (s : V → ℕ) (I : V → Prop) (k : Fin K) :
    T.Known k.val fun ω => G.c k ω • keep (fun _ y => I y)
      (coefRest (G.F ω) (G.γ ω) site s k) := by
  intro ω ω' hs
  have h1 : ((G.c k ω, k.val < (G.F ω).τ), ((G.F ω).second k, (G.F ω).third k)) =
      ((G.c k ω', k.val < (G.F ω').τ), ((G.F ω').second k, (G.F ω').third k)) :=
    G.law.known k ω ω' hs
  have h2 : G.γ ω k = G.γ ω' k := G.known k ω ω' hs
  simp only [Prod.mk.injEq] at h1
  refine Matrix.ext fun x y => ?_
  simp only [coefRest,keep,Flow.on,of_apply,Matrix.smul_apply,h1.1.1,h1.1.2,h1.2.1,h2,G.same ω ω']

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.ActiveFamily
end
