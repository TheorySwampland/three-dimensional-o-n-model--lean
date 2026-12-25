module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Square.Step
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Doob

/-! The drift of a symmetric matrix martingale on a regular finite tree, for the square
function of positive/dominance.md: one step in the mean, and the exchange of the value at
an early time for the final value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {m : Type} [Fintype m]
variable {H : ℕ → Ω → Matrix m m ℝ} {κ : ℝ} {s t : ℕ}

theorem Tree.Martingale.known {E : Type} [AddCommGroup E] [Module ℝ E] {M : ℕ → Ω → E}
    (h : T.Martingale M) (s : ℕ) : T.Known s (M s) := by
  rw [h s]
  exact T.known_cond s _

/-- The conditional mean of the square of one step. -/
def gain (T : Tree Ω) (H : ℕ → Ω → Matrix m m ℝ) (s : ℕ) : Ω → Matrix m m ℝ :=
  T.cond s fun ω => (H (s+1) ω - H s ω) * (H (s+1) ω - H s ω)

theorem gain_posSemidef (hs : ∀ s ω, (H s ω)ᵀ = H s ω) (s : ℕ) (ω : Ω) :
    (gain T H s ω).PosSemidef :=
  Tree.cond_posSemidef (fun ω => posSemidef_mul_self (by rw [transpose_sub, hs, hs])) ω

theorem cond_trace_mul {P : Ω → Matrix m m ℝ} (hP : T.Known s P) (X : Ω → Matrix m m ℝ) (ω : Ω) :
    T.cond s (fun ω => trace (P ω * X ω)) ω = trace (P ω * T.cond s X ω) :=
  Tree.cond_known_map hP
    (fun A => (traceLinearMap m ℝ ℝ).comp (LinearMap.mulLeft ℝ A)) X ω

theorem trace_mul_le_cond (hT : T.Regular κ) {P : Matrix m m ℝ} (hP : P.PosSemidef)
    {X : Ω → Matrix m m ℝ} (hX : ∀ ω, (X ω).PosSemidef) (k : T.Known (s+1) X) (ω : Ω) :
    κ * trace (P * X ω) ≤ trace (P * T.cond s X ω) := by
  rw [← cond_trace_mul (P := fun _ => P) (Tree.known_const P)]
  exact hT.le_cond (fun ω => trace_posSemidef_mul_nonneg hP (hX ω)) (k.comp fun A => trace (P * A)) ω

/-- One step of the moment of the fourth trace. -/
theorem exists_mean_quartic_le (n : ℕ) (hκ : 0 < κ) : ∃ C, 0 ≤ C ∧
    ∀ (Ω : Type) [Fintype Ω] (T : Tree Ω), T.Regular κ → ∀ (m : Type) [Fintype m]
      (H : ℕ → Ω → Matrix m m ℝ), T.Martingale H → (∀ s ω, (H s ω)ᵀ = H s ω) → ∀ s : ℕ,
      T.mean (fun ω => quartic (H (s+1) ω) ^ (n+1)) ≤ T.mean (fun ω => quartic (H s ω) ^ (n+1)) +
        C * T.mean fun ω => (quartic (H s ω) + trace (gain T H s ω * gain T H s ω)) ^ n *
          (trace (H s ω * H s ω * gain T H s ω) + trace (gain T H s ω * gain T H s ω)) := by
  obtain ⟨C,hC,h⟩ := exists_quartic_pow_le n hκ
  refine ⟨C, hC, fun Ω _ T hT m _ H hH hs s => ?_⟩
  let D : Ω → Matrix m m ℝ := fun ω => H (s+1) ω - H s ω
  have hD (ω : Ω) : (D ω)ᵀ = D ω := by simp only [D, transpose_sub, hs]
  have hDk : T.Known (s+1) D := (hH.known (s+1)).comp₂ ((hH.known s).mono s.le_succ) (· - ·)
  have hD2 (ω : Ω) : (D ω * D ω).PosSemidef := posSemidef_mul_self (hD ω)
  have hG (ω : Ω) : (gain T H s ω).PosSemidef := gain_posSemidef hs s ω
  have hDk2 : T.Known (s+1) fun ω => D ω * D ω := hDk.comp fun A => A * A
  have h1 (ω : Ω) : κ * trace (H s ω * H s ω * (D ω * D ω)) ≤
      trace (H s ω * H s ω * gain T H s ω) :=
    trace_mul_le_cond hT (posSemidef_mul_self (hs s ω)) hD2 hDk2 ω
  have h2 (ω : Ω) : κ ^ 2 * quartic (D ω) ≤ trace (gain T H s ω * gain T H s ω) := by
    have h3 : κ * quartic (D ω) ≤ trace (D ω * D ω * gain T H s ω) :=
      trace_mul_le_cond hT (hD2 ω) hD2 hDk2 ω
    have h4 : κ * trace (gain T H s ω * (D ω * D ω)) ≤ trace (gain T H s ω * gain T H s ω) :=
      trace_mul_le_cond hT (hG ω) hD2 hDk2 ω
    rw [trace_mul_comm] at h4
    linarith [mul_le_mul_of_nonneg_left h3 hκ.le, sq κ, mul_assoc κ κ (quartic (D ω))]
  have h5 : T.mean (fun ω => quartic (H s ω) ^ n * trace (H s ω * H s ω * (H s ω * D ω))) = 0 := by
    let P : Ω → Matrix m m ℝ := fun ω => quartic (H s ω) ^ n • (H s ω * H s ω * H s ω)
    have hP : T.Known s P := (hH.known s).comp fun A => quartic A ^ n • (A * A * A)
    have h6 : T.cond s D = fun _ => 0 := by
      rw [T.cond_sub, ← hH s, Tree.cond_of_known (hH.known s)]
      simp only [sub_self]
    have h7 := T.mean_cond s fun ω => trace (P ω * D ω)
    have h8 : T.cond s (fun ω => trace (P ω * D ω)) = fun _ => 0 := funext fun ω => by
      rw [cond_trace_mul hP, h6, Matrix.mul_zero, trace_zero]
    rw [h8, T.mean_const] at h7
    refine Eq.trans ?_ h7.symm
    simp only [P, smul_mul_assoc, trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have h6 : T.mean (fun ω => quartic (H (s+1) ω) ^ (n+1)) ≤ T.mean fun ω => quartic (H s ω) ^ (n+1) +
      4 * (n+1) * (quartic (H s ω) ^ n * trace (H s ω * H s ω * (H s ω * D ω))) +
      C * ((quartic (H s ω) + trace (gain T H s ω * gain T H s ω)) ^ n *
        (trace (H s ω * H s ω * gain T H s ω) + trace (gain T H s ω * gain T H s ω))) := by
    refine Tree.mean_mono fun ω => ?_
    have h7 := h m (H s ω) (D ω) (gain T H s ω) (hs s ω) (hD ω) (h1 ω) (h2 ω)
    simpa only [D, add_sub_cancel] using h7
  rwa [T.mean_add, T.mean_add, T.mean_mul, T.mean_mul, h5, mul_zero, add_zero] at h6

/-- The square of a martingale increases in the conditional mean. -/
theorem trace_square_le_cond (hH : T.Martingale H) (hs : ∀ s ω, (H s ω)ᵀ = H s ω) (hst : s ≤ t)
    {P : Ω → Matrix m m ℝ} (hP : T.Known s P) (hP0 : ∀ ω, (P ω).PosSemidef) (ω : Ω) :
    trace (H s ω * H s ω * P ω) ≤ T.cond s (fun ω => trace (H t ω * H t ω * P ω)) ω := by
  let N : Ω → Matrix m m ℝ := fun ω => H t ω - H s ω
  let R : Ω → Matrix m m ℝ := fun ω => P ω * H s ω + H s ω * P ω
  have hR : T.Known s R := hP.comp₂ (hH.known s) fun A B => A * B + B * A
  have h1 : T.cond s N = fun _ => 0 := by
    rw [T.cond_sub, hH.cond_eq (hH.known s) hst, Tree.cond_of_known (hH.known s)]
    simp only [sub_self]
  have h2 (ω : Ω) : trace (H s ω * H s ω * P ω) + trace (R ω * N ω) ≤
      trace (H t ω * H t ω * P ω) := by
    have h3 : 0 ≤ trace (N ω * N ω * P ω) :=
      trace_posSemidef_mul_nonneg (posSemidef_mul_self (by simp only [N, transpose_sub, hs])) (hP0 ω)
    have h4 : H t ω = H s ω + N ω := (add_sub_cancel _ _).symm
    have h5 : trace (H s ω * N ω * P ω) = trace (P ω * H s ω * N ω) := by
      rw [trace_mul_comm, Matrix.mul_assoc]
    have h6 : trace (N ω * H s ω * P ω) = trace (H s ω * P ω * N ω) := by
      rw [Matrix.mul_assoc, trace_mul_comm]
    rw [h4]
    simp only [R, Matrix.add_mul, Matrix.mul_add, trace_add, h5, h6]
    linarith
  have h3 := Tree.cond_mono (T := T) (s := s) h2 ω
  have h4 : T.Known s fun ω => trace (H s ω * H s ω * P ω) :=
    (hH.known s).comp₂ hP fun A B => trace (A * A * B)
  rw [T.cond_add, Tree.cond_of_known h4] at h3
  beta_reduce at h3
  rwa [cond_trace_mul hR, h1, Matrix.mul_zero, trace_zero, add_zero] at h3

/-- The exchange of an early value for a later one, against known factors. -/
theorem mean_trace_square_le (hH : T.Martingale H) (hs : ∀ s ω, (H s ω)ᵀ = H s ω) (hst : s ≤ t)
    {P : Ω → Matrix m m ℝ} (hP : T.Known s P) (hP0 : ∀ ω, (P ω).PosSemidef)
    {k : Ω → ℝ} (hk : T.Known s k) (hk0 : ∀ ω, 0 ≤ k ω) :
    T.mean (fun ω => k ω * trace (H s ω * H s ω * P ω)) ≤
      T.mean fun ω => k ω * trace (H t ω * H t ω * P ω) := by
  rw [← T.mean_cond s fun ω => k ω * trace (H t ω * H t ω * P ω), Tree.cond_known_mul hk]
  exact Tree.mean_mono fun ω =>
    mul_le_mul_of_nonneg_left (trace_square_le_cond hH hs hst hP hP0 ω) (hk0 ω)

/-- The square root of the fourth trace is a submartingale. -/
theorem sqrt_quartic_le_cond (hH : T.Martingale H) (hs : ∀ s ω, (H s ω)ᵀ = H s ω) (s : ℕ) (ω : Ω) :
    √(quartic (H s ω)) ≤ T.cond s (fun ω => √(quartic (H (s+1) ω))) ω := by
  have h0 (s : ℕ) (ω : Ω) := quartic_nonneg (hs s ω)
  have h1 := trace_square_le_cond hH hs s.le_succ ((hH.known s).comp fun A => A * A)
    (fun ω => posSemidef_mul_self (hs s ω)) ω
  have h2 (ω : Ω) : trace (H (s+1) ω * H (s+1) ω * (H s ω * H s ω)) ≤
      √(quartic (H s ω)) * √(quartic (H (s+1) ω)) := by
    rw [← Real.sqrt_mul (h0 s ω)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_comm]
    exact trace_square_sq_le (by rw [transpose_mul, hs]) (by rw [transpose_mul, hs])
  have h3 := h1.trans (Tree.cond_mono h2 ω)
  have h4 : T.Known s fun ω => √(quartic (H s ω)) := (hH.known s).comp fun A => √(quartic A)
  rw [Tree.cond_known_mul h4] at h3
  have h5 : trace (H s ω * H s ω * (H s ω * H s ω)) = √(quartic (H s ω)) * √(quartic (H s ω)) :=
    (Real.mul_self_sqrt (h0 s ω)).symm
  rw [h5] at h3
  rcases (Real.sqrt_nonneg (quartic (H s ω))).eq_or_lt with h6 | h6
  · rw [← h6]
    exact Tree.cond_nonneg (fun _ => Real.sqrt_nonneg _) ω
  · exact le_of_mul_le_mul_left h3 h6

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
