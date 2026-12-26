module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Ledge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Moment

/-! The terminal rows of positive/controller.md in moment norm. The tested jump of
onset/jump.md is included among the seven costs of a segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.JumpTerrace

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {q B : ℝ}

private theorem square_moment (T : Tree Ω) (hq : 0 < q) (f : Ω → ℝ) :
    T.moment (q/2) (fun ω => f ω ^ 2) = T.moment q f ^ 2 := by
  have h := T.moment_pow (show 0 < q/2 by positivity) (show (0:ℝ) < 2 by norm_num) f
  rw [show 2 * (q/2) = q by ring] at h
  simpa only [Real.rpow_two, sq_abs] using h

variable {K : ℕ} {n X Y : Type} [Fintype n] [DecidableEq n] [Fintype Y] [DecidableEq Y]
  {ζ C₀ β : ℝ} {i₀ : ℕ} (S : JumpTerrace T K n X Y ζ C₀ β i₀)

theorem toll_nonneg (hβ : 0 ≤ β) (ω : Ω) : 0 ≤ S.toll ω := by
  have hc := norm_nonneg 4 (S.column ω)
  have hw : 0 ≤ S.waste ω := norm_nonneg _ _
  have hj := S.jump_nonneg ω
  rw [toll]
  positivity

/-- A common bound on the seven moment norms gives the required half-order bound on the cost. -/
theorem toll_le (hq : 2 ≤ q) (hβ : 0 ≤ β)
    (h₁ : T.moment q (S.full S.row S.col) ≤ B)
    (h₂ : T.moment q (S.full S.col S.row) ≤ B)
    (h₃ : T.moment q S.rough ≤ B)
    (h₄ : T.moment q (fun ω => (2:ℝ)^i₀ * √β * √(norm 4 (S.column ω))) ≤ B)
    (h₅ : T.moment q (fun ω => √β * √(S.waste ω)) ≤ B)
    (h₆ : T.moment q S.drift ≤ B)
    (h₇ : T.moment q (fun ω => (2:ℝ)^i₀ * √(S.jump ω)) ≤ B) :
    T.moment (q/2) S.toll ≤ 7 * B^2 := by
  have hp : 1 ≤ q/2 := by linarith
  have square {f : Ω → ℝ} (h : T.moment q f ≤ B) :
      T.moment (q/2) (fun ω => f ω ^ 2) ≤ B^2 := by
    rw [square_moment T (by linarith)]
    exact pow_le_pow_left₀ (T.moment_nonneg _ _) h 2
  have join {f g : Ω → ℝ} {x y : ℝ} (hf : T.moment (q/2) f ≤ x) (hg : T.moment (q/2) g ≤ y) :
      T.moment (q/2) (fun ω => f ω + g ω) ≤ x+y :=
    (T.moment_add_le hp f g).trans (add_le_add hf hg)
  have hw (ω : Ω) : 0 ≤ S.waste ω := norm_nonneg _ _
  have h := join (join (join (join (join (join (square h₁) (square h₂)) (square h₃))
    (square h₄)) (square h₅)) (square h₆)) (square h₇)
  simp only [mul_pow, Real.sq_sqrt hβ, Real.sq_sqrt (norm_nonneg _ _), Real.sq_sqrt (hw _),
    Real.sq_sqrt (S.jump_nonneg _)] at h
  exact h.trans_eq (by ring)

private theorem moment_of_mean {f g : Ω → ℝ} (hq : 0 < q) (hg : ∀ ω, 0 ≤ g ω)
    {D m : ℝ} (hD : 0 < D) (hm : 0 < m) (hB : 0 ≤ B) (hc : T.moment (q/2) g ≤ 7*B^2)
    (h : T.mean (fun ω => (f ω ^ 2) ^ (q/2)) ≤
      D * ((m^(-(ζ/4000)))^(q/2) * T.mean fun ω => g ω ^ (q/2))) :
    T.moment q f ≤ √(D^((q/2)⁻¹)*7) * m^(-(ζ/8000)) * B := by
  have hp : 0 < q/2 := by positivity
  have h₀ := T.moment_nonneg (q/2) g
  have h₁ : T.moment q f ^ 2 ≤ D^((q/2)⁻¹) * (m^(-(ζ/4000)) * T.moment (q/2) g) := by
    rw [← square_moment T hq, T.moment_le_iff hp (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow hD.le hp.ne',
      Real.mul_rpow (by positivity) h₀, T.moment_rpow hp]
    simpa only [abs_of_nonneg (sq_nonneg (f _)), abs_of_nonneg (hg _)] using h
  have h₂ : (m^(-(ζ/8000)))^2 = m^(-(ζ/4000)) := by
    rw [← Real.rpow_mul_natCast hm.le]
    congr 1
    push_cast
    ring
  refine (sq_le_sq₀ (T.moment_nonneg _ _) (by positivity)).mp (h₁.trans ?_)
  calc _ ≤ D^((q/2)⁻¹) * (m^(-(ζ/4000)) * (7*B^2)) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), h₂]; ring

/-- The terminal row bound with moment inputs at the same exponent as the output. -/
theorem moment_le {ζ C₀ : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀)
    {q : ℝ} (hq : 2 ≤ q) :
    ∃ C > 0, ∀ {Ω : Type} [Fintype Ω] {T : Tree Ω} {K : ℕ} {n X Y : Type} [Fintype n] [DecidableEq n]
      [Fintype Y] [DecidableEq Y] {β : ℝ} {i₀ : ℕ} (S : JumpTerrace T K n X Y ζ C₀ β i₀), 0 < β →
      (∀ k ω x y, S.H k ω x y = S.H k ω y x) → ∀ B ≥ 0,
      T.moment q (S.full S.row S.col) ≤ B → T.moment q (S.full S.col S.row) ≤ B →
      T.moment q S.rough ≤ B →
      T.moment q (fun ω => (2:ℝ)^i₀ * √β * √(norm 4 (S.column ω))) ≤ B →
      T.moment q (fun ω => √β * √(S.waste ω)) ≤ B → T.moment q S.drift ≤ B →
      T.moment q (fun ω => (2:ℝ)^i₀ * √(S.jump ω)) ≤ B →
      T.moment q (fun ω => norm 4 (rows (fun u => S.on u.1.val ω) (stack K fun k =>
        raise S.e S.row S.col S.p k (held (live S.act) S.H k ω)))) ≤
          C * ((2:ℝ)^i₀)^(-(ζ/8000)) * B := by
  obtain ⟨D,hD,h⟩ := rows_le hζ hζ' hC (show 0 < q/2 by linarith)
  refine ⟨√(D^((q/2)⁻¹)*7),by positivity,fun {Ω} _ {T K n X Y} _ _ _ _ {β i₀} S hβ hH B hB
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
  exact moment_of_mean (by linarith) (S.toll_nonneg hβ.le) hD (by positivity) hB
    (S.toll_le hq hβ.le h₁ h₂ h₃ h₄ h₅ h₆ h₇) (h S hβ hH)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.JumpTerrace
end
