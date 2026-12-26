module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Projection

/-! A terminal row reading follows from the cap for the corresponding pair table. The
expectation of the square of the observable costs at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open MeasureTheory Finset Ladder Endpoint
open Walk (Entry Tame)
open Report (Record)
open scoped Classical

variable {Ω V Y : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {K k : ℕ} {T : Walk μ K} {Q : V → Ω → ℝ} {F : Ω → ℝ} {ξ : Record K}

theorem mean_sq_one (hF : Tame μ F) (hf : ∀ ω, |F ω| ≤ 1) (hm : T.mass k ξ ≠ 0) :
    T.mean k ξ (fun ω => F ω ^ 2) ≤ 1 := by
  refine le_trans ?_ (Walk.mean_one hm).le
  refine Walk.ratio_mono (T.density_integrable _ _) (T.density_nonneg _ _)
    (T.mass_nonneg _ _) hF.sq (Tame.const 1) (fun ω => ?_)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hf ω)

theorem read_le [Fintype Y] [DecidableEq Y] (w : Y → ℝ) (a : Y → Entry V)
    (hQ : ∀ x, Tame μ (Q x)) (hF : Tame μ F) (hf : ∀ ω, |F ω| ≤ 1)
    (hm : T.mass k ξ ≠ 0) {p : ℝ} (hp : 1 ≤ p) {U : Matrix Y Y ℝ}
    (hU : Schatten.Below (groupMatrix w a (T.pairTable Q k ξ)) U) :
    ∑ y, (w y * T.single Q F k ξ (a y)) ^ 2 ≤ Schatten.norm p U := by
  refine (T.single_sq_le w a hQ hF k ξ).trans ?_
  exact (mul_le_of_le_one_left (Schatten.top_nonneg _) (mean_sq_one hF hf hm)).trans
    ((Schatten.top_le_norm hp _).trans
      (Schatten.norm_mono hp (groupMatrix_pos _ _ (T.kernel_pair hQ k ξ)) hU))

open Report (Protocol Keeping Regular Shelter groupHeight)

variable {N : ℕ+} {S : Finset Site} {P : Protocol ↥S K} {i j : Fin N}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {R L r : ℕ}
  {I : Type} {pass : I → Record K → SpinConfiguration N → ℝ}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {h : Keeping P (signal i j _) pass g} {hq : Regular (signal i j _) ν.toMeasure}
  {A v β : ℝ} {b : ℤ} {e : Fin r} {U : Set ↥S} {l u t : ℕ}
  {Q' : ↥S → SpinConfiguration N → ℝ} {F' : SpinConfiguration N → ℝ}

theorem sheltered (hQ : ∀ x, Tame ν.toMeasure (Q' x)) (hF : Tame ν.toMeasure F')
    (hf : ∀ ω, |F' ω| ≤ 1) (hm : (h.walk hq).mass k ξ ≠ 0)
    (hs : Shelter h hq Q' A L R v b e U l u β t ξ)
    (hk : k < K) (hl : l ≤ k) (hu : k ≤ u) (ht : k ≤ t) :
    (∑ x : {x : Fin r → ↥S // Group A R b x ∧ x e ∈ U},
      (groupHeight A L R v x.val * (h.walk hq).single Q' F' k ξ ⟨r,x.val⟩)^2) ≤ β := by
  obtain ⟨⟨M,_,hM,hB⟩,_⟩ := hs
  exact (read_le _ _ hQ hF hf hm (by norm_num : (1:ℝ) ≤ 7/2) (hB ⟨k,hk⟩ ht hl hu)).trans hM

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
