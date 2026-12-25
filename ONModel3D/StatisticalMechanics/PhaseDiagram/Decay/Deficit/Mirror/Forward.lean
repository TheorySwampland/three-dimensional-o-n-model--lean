module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Layer

/-! The unshifted part of one layer and its two one-sided corrections, deficit-mirror.md, L2.2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

variable {N : ℕ+} {i j : Fin N} {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration N)}
  {p : ℤ} {K R g w d k : ℕ} {b : ℝ} {a : ℤ → ℝ} {S : Finset Site}
  {o : Site} {E : Site → Site → ℝ}

theorem split_signed (K : ℕ) (f : ℤ → ℝ) :
    ∑ m ∈ Icc (-(K:ℤ)) K, f m =
      f 0 + (∑ m ∈ Icc 1 (K:ℤ), f m) + ∑ m ∈ Icc 1 (K:ℤ), f (-m) := by
  have h₀ : (0:ℤ) ∈ Icc (-(K:ℤ)) K := mem_Icc.2 (by omega)
  have hu : (Icc (-(K:ℤ)) K).erase 0 = Icc 1 (K:ℤ) ∪ Icc (-(K:ℤ)) (-1) := by
    ext m
    simp only [mem_erase, mem_union, mem_Icc]
    omega
  have hd : Disjoint (Icc 1 (K:ℤ)) (Icc (-(K:ℤ)) (-1)) :=
    disjoint_left.2 fun m hm hm' => by
      have h := mem_Icc.1 hm
      have h' := mem_Icc.1 hm'
      omega
  rw [← add_sum_erase _ _ h₀, hu, sum_union hd, add_assoc]
  refine congrArg _ (congrArg _ ?_)
  refine sum_bij' (fun m _ => -m) (fun m _ => -m) ?_ ?_ (by simp) (by simp) (by simp)
  all_goals intro m hm; simp only [mem_Icc] at *; omega

theorem doublet_flip (x y : Site) (m : ℤ) (σ : SpinConfiguration N) :
    doublet i j ν R p w x y m (flip p σ) = doublet i j ν R p w y x (-m) σ := by
  simp only [doublet, signal_flip, reflect_slide, reflect_twice, mul_neg]
  rw [mul_comm]

/-- The part with positive shifts. -/
def forward (i j : Fin N) (ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration N)) (R K : ℕ)
    (p : ℤ) (S : Finset Site) (w : ℕ) (E : Site → Site → ℝ) (a : ℤ → ℝ)
    (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, E x y * ∑ m ∈ Icc 1 (K:ℤ), a m * doublet i j ν R p w x y m σ

theorem forward_support (hs : S ⊆ front₀ p w (2*w) R) :
    DependsOn (forward i j ν R K p S w E a) {x | p + w ≤ x 0} := by
  intro σ τ h
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
    congrArg _ (sum_congr rfl fun m hm => congrArg _ ?_)
  have h₁ := (mem_front₀.1 (hs hx)).1
  have h₂ := (mem_front₀.1 (hs hy)).2.1
  have h₃ : 8 * (w:ℤ) ≤ 8 * w * m :=
    le_mul_of_one_le_right (by positivity) (mem_Icc.1 hm).1
  have eq (z : Site) (hz : p + w ≤ z 0) : signalAt i j ν R z σ = signalAt i j ν R z τ := by
    simp only [signalAt, amp, h z hz]
  exact congrArg₂ (· * ·) (eq _ (by simp only [slide, Matrix.cons_val_zero]; omega))
    (eq _ (by simp only [slide, reflect, Matrix.cons_val_zero]; omega))

theorem layer_split (h : Low o d k b E) (ha : Shift K b a) (σ : SpinConfiguration N) :
    layer i j ν R K p S w E a σ =
      (∑ x ∈ S, ∑ y ∈ S, E x y * (signalAt i j ν R x σ * signalAt i j ν R y (flip p σ))) +
      forward i j ν R K p S w E a σ + forward i j ν R K p S w E a (flip p σ) := by
  simp only [layer, split_signed, ha.zero, one_mul, ha.symmetric, mul_add, sum_add_distrib]
  have hz (x y : Site) : doublet i j ν R p w x y 0 σ =
      signalAt i j ν R x σ * signalAt i j ν R y (flip p σ) := by
    simp only [doublet, signal_flip, mul_zero, slide_zero]
  simp only [hz, forward, doublet_flip]
  refine congrArg _ ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => congrArg (· * _) (h.symmetric x y)

/-- A row of the projected field. -/
def projected (i j : Fin N) (ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration N))
    (R : ℕ) (S : Finset Site) (E : Site → Site → ℝ) (x : Site) (σ : SpinConfiguration N) : ℝ :=
  ∑ y ∈ S, E x y * signalAt i j ν R y σ

theorem projected_pair (h : Low o d k b E) (hS : ∀ x ∈ S, cell o d x ⊆ S)
    (σ τ : SpinConfiguration N) :
    ∑ z ∈ S, projected i j ν R S E z σ * projected i j ν R S E z τ =
      ∑ x ∈ S, ∑ y ∈ S, E x y * (signalAt i j ν R x σ * signalAt i j ν R y τ) := by
  simp only [projected, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have he := (h.toLocal.rowGram_eq (hS x hx) y).symm.trans (congrFun (congrFun h.gram x) y)
  rw [← he, sum_mul]
  exact sum_congr rfl fun z _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
