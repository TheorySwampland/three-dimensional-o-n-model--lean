module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Moment.Two

/-! The same order of moment controls the phase averages and the extra
individual endpoint. The constant is independent of the phase count and
of the report strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.ActiveFamily

open Matrix Finset Schatten Endpoint

variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] {T : Schatten.Tree Ω}
  {K m : ℕ} {site : Fin K → V}
  {G : ActiveFamily T site m} {p a u : ℝ} {I : V → Prop} {s : V → ℕ}

theorem exists_bound (r : ℕ) (hr : 1 ≤ r) : ∃ C, 0 ≤ C ∧
    ∀ {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Nonempty Ω] {T : Schatten.Tree Ω}
      {K m : ℕ} {site : Fin K → V} {G : ActiveFamily T site m} {a u : ℝ} {I : V → Prop}
      {s : V → ℕ}, G.Input (4*r) I a u → Active site G.step G.start s →
        T.moment (4*r) (G.total s I) ≤ C * u := by
  obtain ⟨D,hD,h₃⟩ := exists_three r hr
  obtain ⟨A,hA,h₂⟩ := two_moment r hr (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨B,hB,h₁⟩ := square_moment r hr (show (0:ℝ) < 1/4 by norm_num)
  let E := A * (8*D+10) + 9
  let L := B * (2*D+1) + 9
  have hE : 0 ≤ E := by unfold E; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨E + D + L + E + D,by positivity,fun {Ω V} _ _ _ _ {T K m site G a u I s} H hs => ?_⟩
  obtain ⟨h₃',hg₃⟩ := h₃ H
  have h₂' {t} (ht : Active site G.step G.start t) :
      T.moment (4*r) (fun ω => changeTwo (G.F ω) t I) ≤ E * u := by
    refine H.second_change ht ?_
    rw [mul_assoc]
    exact (h₂ G.regular G.noise t (fun _ y => I y) G.law.strength
      (G.law.known_two _) (fun ω => (G.law.symmetric ω).second)).trans
      (mul_le_mul_of_nonneg_left (H.square ht hg₃) hA)
  have h₁' {t} (ht : Active site G.step G.start t) :
      T.moment (4*r) (fun ω => changeRest (G.F ω) (G.γ ω) site t I) ≤ L * u := by
    refine H.rest_change ht ?_
    rw [mul_assoc]
    exact (h₁ G.regular G.noise (θ := fun ω => (G.F ω).θ) (B := fun ω k =>
      keep (fun _ y => I y) (coefRest (G.F ω) (G.γ ω) site t k))
      G.law.strength (G.known_rest t I)).trans (mul_le_mul_of_nonneg_left (H.rest_rows ht hg₃) hB)
  have hu := H.bound
  have hg₂ : T.moment (4*r) (fun ω => gapTwo (G.F ω) G.start I) ≤ E * u :=
    moment_root_le T hr (X := fun t ω => changeTwo (G.F ω) (fun x => G.start x t) I)
      (by positivity) fun t => h₂' (G.phase t)
  have hg₁ : T.moment (4*r) (fun ω => gapRest (G.F ω) (G.γ ω) site G.start I) ≤ L * u :=
    moment_root_le T hr (X := fun t ω =>
      changeRest (G.F ω) (G.γ ω) site (fun x => G.start x t) I)
      (by positivity) fun t => h₁' (G.phase t)
  unfold total changes
  simp only [add_mul]
  refine (T.moment_add_le H.positive _ _).trans (add_le_add ?_ (h₃' hs))
  refine (T.moment_add_le H.positive _ _).trans (add_le_add ?_ (h₂' hs))
  refine (T.moment_add_le H.positive _ _).trans (add_le_add ?_ hg₁)
  exact (T.moment_add_le H.positive _ _).trans (add_le_add hg₂ hg₃)

theorem pair_le (G : ActiveFamily T site m) (hp : 1 ≤ p) (I : V → Prop) (s : V → ℕ) :
    T.moment p (fun ω => gapTwo (G.F ω) G.start I) ≤ T.moment p (G.total s I) :=
  moment_majorant hp (fun _ => root_nonneg _) fun ω =>
    (changes_le (show changes (G.F ω) (G.γ ω) site G.start s I ≤ G.total s I ω from le_rfl)).1

theorem triple_le (G : ActiveFamily T site m) (hp : 1 ≤ p) (I : V → Prop) (s : V → ℕ) :
    T.moment p (fun ω => gapThree (G.F ω) G.start I) ≤ T.moment p (G.total s I) :=
  moment_majorant hp (fun _ => root_nonneg _) fun ω =>
    (changes_le (show changes (G.F ω) (G.γ ω) site G.start s I ≤ G.total s I ω from le_rfl)).2.1

theorem rest_le (G : ActiveFamily T site m) (hp : 1 ≤ p) (I : V → Prop) (s : V → ℕ) :
    T.moment p (fun ω => gapRest (G.F ω) (G.γ ω) site G.start I) ≤ T.moment p (G.total s I) :=
  moment_majorant hp (fun _ => root_nonneg _) fun ω =>
    (changes_le (show changes (G.F ω) (G.γ ω) site G.start s I ≤ G.total s I ω from le_rfl)).2.2.1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.ActiveFamily
end
