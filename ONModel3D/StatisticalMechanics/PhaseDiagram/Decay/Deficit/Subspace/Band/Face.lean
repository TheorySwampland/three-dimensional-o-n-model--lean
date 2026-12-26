module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Expansion

/-! A coarse coordinate on the mirror contributes no fine reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Table.Moment

variable {A ε b : ℝ} {R r k f : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
    {T : Finset (Fin f)}

/-- A single vanishing linear factor annihilates the Appell tensor. -/
theorem appell_zero {Ω J : Type} [MeasurableSpace Ω] [DecidableEq J] [Fintype J]
    {E : (Ω → ℝ) → ℝ} {Q : J → Ω → ℝ} {e : J} (hE : Expectation E)
    (h₁ : E (fun _ => 1) = 1) (hQ : ∀ j, Bounded (Q j)) (he : Q e = 0) :
    Tensor.appell E Q id = 0 := by
  let S : J → Finset ℕ := fun _ => {0}
  let w (j : J) (_ : ℕ) : ℝ := if j = e then 0 else 1
  let F (j : J) (_ : ℕ) := Q j
  have h : combine S w F = Q := by
    funext j σ
    by_cases hj : j = e
    · simp [combine, S, w, F, hj, he]
    · simp [combine, S, w, F, hj]
  funext σ
  have hh := appell_sum S w (Q := F) hE h₁ (fun j _ => hQ j) σ
  rw [h] at hh
  rw [hh]
  exact sum_eq_zero fun z _ => mul_eq_zero_of_left
    (prod_eq_zero (mem_univ e) (by simp [w])) _

theorem Basis.fine_support (P : Basis M k b) (x : Fin f → Site)
    (hx : x ∈ Fintype.piFinset fun e => Terminal.zone A R r p (e ∈ T))
    (hn : fine (state ν.toMeasure) (signalAt i j ν R) (P.projected (signalAt i j ν R))
       T x ≠ 0) :
    ∃ l : Fin f → Fin M.B, x ∈ Fintype.piFinset (M.region T l) := by
  have he (e : Fin f) : ∃ m : Fin M.B, x e ∈ if e ∈ T then M.far else M.S m := by
    have hz := Fintype.mem_piFinset.mp hx e
    by_cases h : e ∈ T
    · simp only [h, ite_true] at hz ⊢
      exact ⟨⟨0, M.one⟩, M.far_cover hz⟩
    simp only [h, ite_false] at hz ⊢
    refine (M.cover _ hz).resolve_left fun hs => hn ?_
    have hQ := signal_bound i j ν R
    exact appell_zero expectation_state (Mirror.state_one ν)
      (residual_bounded hQ (P.projected_bounded hQ) x) (e := e)
      (by simp only [residual, Terminal.assigned, ite_eq_right h, P.projected_face _ hs, sub_self])
  choose l hl using he
  exact ⟨l, Fintype.mem_piFinset.mpr hl⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
