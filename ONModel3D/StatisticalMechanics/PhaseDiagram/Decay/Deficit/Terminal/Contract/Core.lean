module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Portion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Matrix.Inside

/-! Specialize the many-column bound to the ordinary part of the visible slab.
All mixed blocks are covered by the thin zero-field estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset Table.Partition MeasureTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {A C B s w : ℝ} {p : ℤ} {R r b m : ℕ} {D : Finset Site}
  {E F : (SpinConfiguration N → ℝ) → ℝ}

theorem core_mixed (h : Setting β ν i j) (hh : Region s w A R r p)
    (hz : Prior i j ν A C R r) (hm : m*b ≤ r) :
    Mixed (m := m) (b := b) (blocks (state ν.toMeasure)
      (scaled i j ν R (core (slab s w R) A R r p))) ((r:ℝ)^(-100:ℝ)) := by
  intro U _ d _ hd hd'
  obtain ⟨x,hx⟩ := hd
  obtain ⟨y,hy⟩ := hd'
  have h₂ : 2 ≤ Fintype.card ↥U :=
    Fintype.one_lt_card_iff.mpr ⟨x,y,fun e => hy (e ▸ hx)⟩
  let V := core (slab s w R) A R r p
  let X := fun _ : ↥U => V
  have hν := (Growth.reflected h.state).1
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  by_cases h₃ : Fintype.card ↥U ≤ 3
  · have h₁ : Cross (13/4) (bend d (clip (slab s w R) X (baseJet i j ν R))) ((r:ℝ)^(-500:ℝ)) :=
      hz.pure hh hν h₂ h₃ d ⟨x,hx⟩ ⟨y,hy⟩ (fun _ => subset_rfl)
    refine (Cross.bound (by norm_num : (1:ℝ) ≤ 13/4)
      (Cross.inside (by norm_num) h₁ (U := V) core_sub (fun _ => subset_rfl))).mono ?_
    rw [Fintype.card_coe] at h₃
    exact Real.rpow_le_rpow_of_exponent_le hh.order' (by
      have : (#U:ℝ) ≤ 3 := by exact_mod_cast h₃
      linarith)
  · have h₄ : Fintype.card ↥U ≤ 2*r := by
      rw [Fintype.card_coe]
      have hu : #U ≤ m*b := by simpa [Slot] using card_le_univ U
      omega
    have hf : Fits (slab s w R) A R r p X ∅ := ⟨fun _ => core_forward,fun _ _ => subset_rfl⟩
    have h₁ := hz.square hh hν (by omega) h₄ hf
    rw [Fintype.card_coe,card_empty,Nat.cast_zero,mul_zero,add_zero,rect_size] at h₁
    refine (isCross_bound.bending _ _).mono (h₁.trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le hh.order' (by linarith [Nat.cast_nonneg (α := ℝ) #U])

theorem shifted_empty {J V Ω : Type} [Fintype J] [DecidableEq J] [IsEmpty J]
    (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (u : V → ℝ) (x : J → V) :
    shifted E Q u x = fun _ => 1 := by
  funext ω
  rw [shifted,corrected_eq,univ_eq_empty]
  erw [wick_eq,expo_empty]

theorem core_vector (hh : Region s w A R r p) (hm : m*b ≤ r)
    (hp : Projected i j ν A R r p B E F) (hF : |F (fun _ => 1)| ≤ 1)
    (U : Finset (Slot m b)) :
    let V := core (slab s w R) A R r p
    let Q := scaled i j ν R V
    size (vector (state ν.toMeasure) F Q (fun y => E (Q y)) U) ≤
      (r:ℝ)^((0.30:ℝ)*#U+0.002*r) := by
  intro V Q
  rcases U.eq_empty_or_nonempty with h₀ | h₁
  · let : IsEmpty ↥U := ⟨fun a => absurd a.property (by simp [h₀])⟩
    have he : size (vector (state ν.toMeasure) F Q (fun y => E (Q y)) U) = |F (fun _ => 1)| := by
      simp [size,vector,shifted_empty,Real.sqrt_sq_eq_abs]
    rw [he]
    exact hF.trans (Real.one_le_rpow hh.order' (by positivity))
  have h₂ : Fintype.card ↥U ≤ 2*r := by
    rw [Fintype.card_coe]
    have hu : #U ≤ m*b := by simpa [Slot] using card_le_univ U
    omega
  have h₃ : 1 ≤ Fintype.card ↥U := by rw [Fintype.card_coe]; exact card_pos.mpr h₁
  have h₄ (a : ↥U) : V ⊆ zone A R r p (a ∈ (∅ : Finset ↥U)) := by
    simpa only [portion,ite_eq_right (notMem_empty a)] using hh.zone_mem (T := ∅) a
  have hv := hp.le h₃ h₂ h₄
  rw [card_empty,Nat.cast_zero,mul_zero,add_zero,Fintype.card_coe,rect_size] at hv
  exact hv

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
