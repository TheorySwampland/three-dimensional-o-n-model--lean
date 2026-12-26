module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction.Slab

/-! Transfer the small low-order operator bound to differences of cumulants on
the ordinary region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction

open Finset MeasureTheory Table.Partition Table.Symmetric

variable {α γ : Type} [Fintype α] [Fintype γ] {p c d : ℝ}

theorem cross_sub (hp : 1 < p) {M N : α → γ → ℝ} (hM : Cross p M c) (hN : Cross p N d) :
    Cross p (fun x y => M x y - N x y) (c+d) := by
  intro _
  exact (Schatten.norm_sub_le hp (Matrix.of M) (Matrix.of N)).trans (add_le_add hM hN)

theorem cross_higher {M : α → γ → ℝ} (h : Cross p M c) {q : ℝ} (hp : 0 < p) (hq : p ≤ q) :
    Cross q M c := by intro _; exact (norm_down hp hq _).trans h

variable {Ω V J : Type} [Fintype V] [DecidableEq J] [Fintype J]

theorem cross_slot (hp : 1 < p) (a : J) {T : (J → V) → ℝ}
    (d : J → Prop) [DecidablePred d] (hd : ∀ i, d i ↔ i = a)
    (h : Cross p (bend d T) c) : Cross p (Tensor.slot a T) c := by
  let f (x : V) (_ : {i // d i}) := x
  have hf : Function.Injective f := fun _ _ h => congrFun h ⟨a,(hd a).mpr rfl⟩
  let g : ({i // i ≠ a} → V) ≃ ({i // ¬d i} → V) :=
    (Equiv.subtypeEquivRight fun i => not_congr (hd i).symm).arrowCongr (Equiv.refl _)
  intro _
  refine Eq.mp (congrArg (fun M => Schatten.norm p (Matrix.of M) ≤ c) ?_)
    (h.part hp hf g.injective)
  funext x y
  refine congrArg T (funext fun i => ?_)
  by_cases hi : i = a
  · rw [dite_eq_left hi,dite_eq_left ((hd i).mpr hi)]
  · rw [dite_eq_right hi,dite_eq_right (fun h => hi ((hd i).mp h))]
    rfl

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
    {R r : ℕ} {A s w C : ℝ} {z : ℤ}
    {H : (SpinConfiguration N → ℝ) → ℝ}

theorem core_zero (h : Setting β ν i j) (hh : Region s w A R r z)
    (hz : Prior i j ν A C R r) :
    CoreSmall r (state ν.toMeasure) (scaled i j ν R (core (slab s w R) A R r z)) := by
  intro J _ _ h₂ h₃ d _ ha hb _
  let V := core (slab s w R) A R r z
  let X := fun _ : J => V
  have h₁ : Cross (13/4) (bend d (clip (slab s w R) X (baseJet i j ν R))) ((r:ℝ)^(-500:ℝ)) :=
    hz.pure hh (Growth.reflected h.state).1 h₂ h₃ d ha hb (fun _ => subset_rfl)
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hh.order' (by norm_num :
    (-500:ℝ) ≤ -200))
  exact cross_higher (Cross.inside (by norm_num) h₁ (U := V) core_sub
    (fun _ => subset_rfl)) (by norm_num) (by norm_num)

theorem CoreSmall.slot {E : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} (hE : CoreSmall r E Q)
    (hb : 2 ≤ Fintype.card J) (hb' : Fintype.card J ≤ 3) (a : J) :
    Cross 4 (Tensor.slot a (Tensor.joint E Q)) ((r:ℝ)^(-200:ℝ)) := by
  have : Nontrivial J := ⟨Fintype.one_lt_card_iff.mp hb⟩
  have hn : ∃ i : J, ¬i = a := exists_ne a
  intro _
  refine cross_slot (p := 4) (T := Tensor.joint E Q) (by norm_num) a
    (fun i => i = a) (fun _ => Iff.rfl) ?_
  intro _
  exact hE J hb hb' (fun i => i = a) ⟨a,rfl⟩ hn

theorem small_op {E H : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ}
    (hE : CoreSmall r E Q) (hH : CoreSmall r H Q) (hr : 2 ≤ r)
    (u : V → ℝ) (b : ℕ) (hb : 2 ≤ b) (hb' : b ≤ 3) :
    ∃ a : Fin b, OpBound a (delta E H Q u) ((r:ℝ)^(-150:ℝ)) := by
  let a : Fin b := ⟨0,by omega⟩
  have h₃ : Cross 4 (Tensor.slot a (delta E H Q u)) ((r:ℝ)^(-200:ℝ)+(r:ℝ)^(-200:ℝ)) := by
    have he : delta (J := Fin b) E H Q u = fun x => Tensor.joint H Q x - Tensor.joint E Q x := by
      funext x
      simp only [delta,Fintype.card_fin,ite_eq_right (by omega : b ≠ 1),add_zero]
    rw [he]
    intro _
    exact cross_sub (M := Tensor.slot a (Tensor.joint H Q))
      (N := Tensor.slot a (Tensor.joint E Q)) (by norm_num : (1:ℝ) < 4)
      (hH.slot (by simpa) (by simpa) a) (hE.slot (by simpa) (by simpa) a)
  have hb₀ : Bound (Tensor.slot a (delta E H Q u)) ((r:ℝ)^(-200:ℝ)+(r:ℝ)^(-200:ℝ)) :=
    Cross.bound (by norm_num : (1:ℝ) ≤ 4) h₃
  refine ⟨a,(hb₀.mono (c' := (r:ℝ)^(-150:ℝ)) ?_).2⟩
  have hr₂ : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr₁ : (1:ℝ) ≤ r := by linarith
  rw [← two_mul,mul_comm]
  refine (mul_le_mul_of_nonneg_left hr₂ (by positivity : 0 ≤ (r:ℝ)^(-200:ℝ))).trans ?_
  rw [← Real.rpow_add_one (by positivity : (r:ℝ) ≠ 0)]
  exact Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction
end
