module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Along
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Slot
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Polynomial

/-! Using a common translated mirror estimate for all choices and powers of the fine bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Filter Finset

variable {N : ℕ+} {β A ε b C : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {i j : Fin N} {R r k K L f : ℕ} {p : ℤ} {M : Mesh A R r p ε} {a : ℤ → ℝ}

/-- A prescribed product of frequency bands can be used up to this scalar
moment order. Only the exceptional slots cost an additional power of r. -/
def Reflected (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Basis M k b) (K : ℕ) (a : ℤ → ℝ) (L : ℕ) (C : ℝ) : Prop :=
  ∀ f n : ℕ, f+n ≤ multiple L * r → ∀ (T : Finset (Fin f)) (l : Fin f → Fin M.B)
    (D : Band M k b T l),
    |∫ σ, Mirror.paired i j ν R p (M.region T l) (fun _ => origin p) D.d D.H σ *
      overlap i j ν R K p M.S M.w (fun t => P.E (M.d t)) a σ ^ n ∂ν.toMeasure| ≤
        (r:ℝ)^(0.53*((f+n:ℕ):ℝ) + extra A C * T.card)

/-- Applying the uniform mirror estimate after the choices of geometry, cell
size and polynomial degree. L can be chosen arbitrarily late. -/
theorem reflection (hm : MirrorMoment i j ν) :
    ∃ A₀ ≥ (10:ℝ), ∃ C ≥ (1:ℝ), ∃ K : ℕ, ∃ η₁ > (0:ℝ),
      ∀ A ≥ A₀, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ b ≥ (1:ℝ), ∀ a : ℤ → ℝ, Shift K b a →
      ∀ η : ℝ, 0 < η → η ≤ η₁ → extra A C * (ε+η) ≤ 0.01 → ∀ C₀ : ℝ, ∀ L : ℕ,
        Along i j ν η C₀ fun R r => ∀ {p : ℤ} {M : Mesh A R r p ε} (P : Basis M k b),
          Reflected i j ν P K a L C := by
  obtain ⟨κ, hκ, s, hs, C, hC, K, η₁, hη₁, h⟩ := hm.uniform
  let A₀ := max 10 (max (3 + 2/κ) (3 + 4/s))
  refine ⟨A₀, le_max_left _ _, C, hC, K, η₁, hη₁,
    fun A hA ε hε hε' => ?_⟩
  have hA₁ : 10 ≤ A := le_of_max_le_left hA
  have hκ' : 2 ≤ (A-3)*κ := (div_le_iff₀ hκ).mp (by
    linarith [show 3 + 2/κ ≤ A from le_of_max_le_left (le_of_max_le_right hA)])
  have hs' : 4 ≤ (A-3)*s := (div_le_iff₀ hs).mp (by
    linarith [show 3 + 4/s ≤ A from le_of_max_le_right (le_of_max_le_right hA)])
  obtain ⟨k₀, hk⟩ := h ε hε hε'
  refine ⟨k₀, fun k hkk b hb a ha η hη hη' hu C₀ L => ?_⟩
  obtain ⟨C₁, hC₁, N₀, hR⟩ := hk k hkk (9*b) η hη hη' C₀
  refine Along.of_late hR ?_
  filter_upwards [Scales.shrink hA₁ N₀, order_allowed hκ.le hκ' L, scalar_factors hC₁ L]
    with r hsml ho hsc R hR p M P f n hn T l D
  have he := hR M.g M.W M.scales.first M.scales.W_pos (hsml M.scales)
    (M.scales.separated hs.le hs') p M.B _ _ _ _ _ a P.layers (enlarge_shift ha P.nine)
    f n (ho M.scales _ hn) T l D.d _ _ D.H D.ordinary (fun e _ => D.exceptional hb e)
  refine he.trans ?_
  simpa only [Nat.cast_add] using M.scales.scalar hε hη hC hu (hsc _ hn) T.card

theorem empty_pair (S : Fin 0 → Finset Site) (u : Fin 0 → Site) (d : Fin 0 → ℕ)
    (H : Fin 0 → Site → Site → ℝ) (σ : SpinConfiguration N) :
    Mirror.paired i j ν R p S u d H σ = 1 := by
  simp [Mirror.paired, rows, appellAt, Table.Partition.appell_eq,
    Table.Partition.removed_empty]

/-- The two scalar inputs for one product of bands, with the pure power
obtained from the same mirror estimate at fine order zero. -/
theorem Reflected.powers {P : Basis M k b} (h : Reflected i j ν P K a L C)
    (ha : Shift K b a) (hC : 1 ≤ C) {T : Finset (Fin f)} {l : Fin f → Fin M.B}
    (D : Band M k b T l) (hf : f ≤ 2*r) :
    Powers ν p (P.forward (signalAt i j ν R)) (D.table i j ν) (P.shift i j ν K a)
      r L f (extra A C * T.card) := by
  let D₀ : Band M k b (∅ : Finset (Fin 0)) Fin.elim0 :=
    ⟨Fin.elim0, Fin.elim0, fun e => Fin.elim0 e, fun e => Fin.elim0 e, fun e => Fin.elim0 e⟩
  have h₀ := h 0 (8 * order L r) (by rw [← order_le]; omega) ∅ Fin.elim0 D₀
  simp only [empty_pair, one_mul, zero_add, card_empty, Nat.cast_zero, mul_zero] at h₀
  have hz : 0 ≤ extra A C * T.card := by
    have hA : 10 ≤ A := M.scales.large
    have hc₀ := zero_le_one.trans hC
    unfold extra
    have : 0 ≤ A+2 := by linarith
    positivity
  constructor
  · simp only [P.dot_shift ha]
    exact (le_abs_self _).trans (h₀.trans (pure_power M.scales.r_pos _))
  · intro n hn
    simp only [P.dot_shift ha, D.pair_eq]
    exact (h f n (by rw [← order_le]; omega) T l D).trans (mixed_power M.scales.r_pos hz _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
