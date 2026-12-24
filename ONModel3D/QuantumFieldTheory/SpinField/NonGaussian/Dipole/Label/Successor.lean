module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Cost

/-! The three outputs of the auxiliary exchange. All estimates here
are on the same cube scale. In particular the ordinary end transferred
from the second copy retains its averaging window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {s r m n : ℕ} {C : ℝ}
  {x y : Site} {X Y Z : List Site} {P N Q : List Slot} {b : Slot}

structure Previous (ν : ProbabilityMeasure (SpinConfiguration 2)) (s r m n : ℕ) (C : ℝ) :
    Prop where
  radius : 2*s ≤ r
  level : Level ν s r m (n+2*m+4) C
  terminal : Terminal ν s C

private theorem receiver_bound (g : Previous ν s r m n C)
    (h : Admissible r (x::X) Y P N) (hm : X.length + Y.length ≤ m)
    (hp : Y.Perm (y::Z)) :
    Bound ν s C [x] [y] (Y.map Slot.window) (.window x::Z.map Slot.fixed) := by
  have hz : Y.length = Z.length + 1 := hp.length_eq
  have hc := (hp.cons x).pairwise h.layout.centers Far.symm
  by_cases h₂ : 2 ≤ m
  · refine g.level _ _ _ _ h₂ (by simp only [List.length_map,List.length_cons]; omega)
      ⟨sampled_layout (D := [x,y]) x hc (all_sampled Y),?_⟩
    simp only [List.length_cons,List.length_nil,List.length_map]
    omega
  · have hZ : Z = [] := List.length_eq_zero_iff.mp (by omega)
    subst Z
    have hY : Y = [y] := List.perm_singleton.mp hp
    subst Y
    exact g.terminal.pair x y (((List.pairwise_cons.mp hc).1 y List.mem_cons_self).mono g.radius)

private theorem ordinary_bound_second (g : Previous ν s r m n C)
    (h : Admissible r (x::X) Y P N) (hm : X.length + Y.length ≤ m)
    (hp : N.Perm (b::Q)) :
    Bound ν s C [x] [] (Y.map Slot.window) (b::.window x::Y.map Slot.fixed) := by
  by_cases h₁ : 1 ≤ m
  · refine g.level _ _ _ _ h₁ (by simp only [List.length_map,List.length_cons]; omega)
      ⟨h.layout.fresh hp,?_⟩
    simp only [List.length_map,List.length_cons,List.length_nil]
    omega
  · have he := h.layout.neg x List.mem_cons_self b (hp.mem_iff.mpr List.mem_cons_self)
    have hY : Y = [] := List.length_eq_zero_iff.mp (by omega)
    subst Y
    exact g.terminal.single x b (he.mono (by have := g.radius; omega))

private theorem window_bound_second (g : Previous ν s r m n C)
    (h : Admissible r (x::X) Y P N) (hm : X.length + Y.length ≤ m)
    (hp : (Y.map Slot.window).Perm (b::Q)) :
    Bound ν s C [x] [] Q (.window x::Y.map Slot.fixed) := by
  have hh := hp.length_eq
  rw [List.length_map,List.length_cons] at hh
  refine g.level _ _ _ _ (by change 1 ≤ m; omega)
    (by simp only [List.length_cons,List.length_map]; omega)
    ⟨sampled_layout (D := [x]) x h.layout.centers (sampled_tail hp),?_⟩
  simp only [List.length_map,List.length_cons,List.length_nil]
  omega

theorem transfer_bound (hν : IsFreeBoundaryState β ν) (g : Previous ν s r m n C)
    (h : Admissible r (x::X) Y P N) (hm : X.length + Y.length ≤ m)
    (hn : P.length + N.length ≤ n) :
    value ν s (x::X) Y P N * auxiliary ν s x Y ≤
      (2*(Y.length:ℝ) + N.length) *
        (C^2 * cost ν s ((x::X).length + Y.length) (P.length+N.length) *
          magnetic ν s ^ (Y.length+1)) := by
  have hd := h.balance
  rw [List.length_cons] at hd
  let B := C^2 * cost ν s ((x::X).length + Y.length) (P.length+N.length) *
    magnetic ν s ^ (Y.length+1)
  refine (transfer hν s x X Y P N).trans ?_
  refine (add_le_add (add_le_add (cut_bound (C := B) ?_) (cut_bound (C := B) ?_))
    (cut_bound (C := B) ?_)).trans_eq ?_
  · intro y Z hp
    have hz : Y.length = Z.length + 1 := hp.length_eq
    have h₁ := g.level X Z (.fixed x::P) (.fixed y::N) (by omega)
      (by simp only [List.length_cons]; omega)
      ⟨h.layout.receiver hp,by simp only [List.length_cons]; omega⟩
    have h₂ := receiver_bound g h hm hp
    exact Bound.product hν h₁ h₂
      (by simp only [List.length_cons,List.length_nil]; omega)
      (by simp only [List.length_cons,List.length_map]; omega)
  · intro b Q hp
    have hq : N.length = Q.length + 1 := hp.length_eq
    have h₁ := g.level X Y (.fixed x::P) Q hm (by simp only [List.length_cons]; omega)
      ⟨h.layout.demote.remove hp,by simp only [List.length_cons]; omega⟩
    have h₂ := ordinary_bound_second g h hm hp
    exact Bound.product hν h₁ h₂
      (by simp only [List.length_cons,List.length_nil]; omega)
      (by simp only [List.length_cons,List.length_map]; omega)
  · intro b Q hp
    have hq := hp.length_eq
    rw [List.length_map,List.length_cons] at hq
    have h₁ := g.level X Y (b::.fixed x::P) N hm (by simp only [List.length_cons]; omega)
      ⟨h.layout.received hp,by simp only [List.length_cons]; omega⟩
    have h₂ := window_bound_second g h hm hp
    exact Bound.product hν h₁ h₂
      (by simp only [List.length_cons,List.length_nil]; omega)
      (by simp only [List.length_cons,List.length_map]; omega)
  · rw [List.length_map]
    unfold B
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
