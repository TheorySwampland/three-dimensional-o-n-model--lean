module

public import ONModel3D.StatisticalMechanics.Directional.Ratio
public import ONModel3D.StatisticalMechanics.Directional.Channel
public import ONModel3D.StatisticalMechanics.Directional.Slice

/-! Conditional density of one spin given its neighbors and the record,
ising-ii/random.md, line 112. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β) (U : Finset Site) (z : M.Record)
    (b : Boundary N) (i : Site)

def localTerm (τ : SpinConfiguration N) (s : Spin N) : ℝ :=
  Real.exp (β * exposure U b i τ s) * M.prob s (z i)

def localZ (τ : SpinConfiguration N) : ℝ :=
  ∫ s, M.localTerm U z b i τ s ∂sphereLaw N

def localValue (s : Spin N) (τ : SpinConfiguration N) : ℝ :=
  M.localTerm U z b i τ s / M.localZ U z b i τ

theorem localTerm_pos (τ : SpinConfiguration N) (s : Spin N) :
    0 < M.localTerm U z b i τ s :=
  mul_pos (Real.exp_pos _) (M.prob_pos _ _)

theorem localTerm_continuous : Continuous (Function.uncurry (M.localTerm U z b i)) :=
  (continuous_const.mul (continuous_exposure U b i)).rexp.mul
    ((M.continuous_prob (z i)).comp continuous_snd)

theorem localZ_pos (τ : SpinConfiguration N) : 0 < M.localZ U z b i τ := by
  have hc := Continuous.uncurry_left τ (M.localTerm_continuous U z b i)
  have hp := M.localTerm_pos U z b i τ
  rw [localZ, integral_pos_iff_support_of_nonneg (fun s => (hp s).le)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    Set.eq_univ_of_forall (s := Function.support (M.localTerm U z b i τ)) (fun s => (hp s).ne'),
    measure_univ]
  exact zero_lt_one

theorem localZ_continuous : Continuous (M.localZ U z b i) := by
  unfold localZ
  simpa only [Measure.restrict_univ] using
    continuous_slice (M.localTerm_continuous U z b i) Set.univ

theorem localValue_pos (s : Spin N) (τ : SpinConfiguration N) :
    0 < M.localValue U z b i s τ :=
  div_pos (M.localTerm_pos U z b i τ s) (M.localZ_pos U z b i τ)

theorem localValue_continuous (s : Spin N) : Continuous (M.localValue U z b i s) :=
  (Continuous.uncurry_right s (M.localTerm_continuous U z b i)).div
    (M.localZ_continuous U z b i) fun τ => (M.localZ_pos U z b i τ).ne'

theorem localValue_depends (s : Spin N) :
    DependsOn (M.localValue U z b i s) (adjacent i : Set Site) := by
  intro σ τ h
  have he : M.localTerm U z b i σ = M.localTerm U z b i τ := by
    funext t
    have hx : exposure U b i σ t = exposure U b i τ t := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [selected, h j hj]
    rw [localTerm, localTerm, hx]
  rw [localValue, localValue, localZ, localZ, he]

theorem localValue_update (s : Spin N) (τ : SpinConfiguration N) (t : Spin N) :
    M.localValue U z b i s (Function.update τ i t) = M.localValue U z b i s τ :=
  M.localValue_depends U z b i s fun _ hj =>
    Function.update_of_ne (ne_of_mem_of_not_mem hj (not_adjacent i)) _ _

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
end
