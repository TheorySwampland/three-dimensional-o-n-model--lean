module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail.Mark

/-! Reorient the segments at odd and even sites of an ordered list
of marked visits. The second trail may traverse the list backwards.
The list need not specify all the visits along an open trail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail

open Bridge.Orientation Bridge.Loop

variable {I : Type}
local notation "B" => List (I × I)

/-- Odd positions receive the negative external ends. -/
def sinks : List I → List I
  | [] => []
  | [x] => [x]
  | x::_::X => x :: sinks X

/-- Even positions receive the positive external ends. -/
def sources : List I → List I
  | [] => []
  | [_] => []
  | _::y::X => y :: sources X

theorem split_perm (X : List I) : (sources X ++ sinks X).Perm X := by
  induction X using List.twoStepInduction with
  | nil => exact .refl _
  | singleton => exact .refl _
  | cons_cons x y X ih _ =>
    rw [sources,sinks,List.cons_append]
    exact (List.perm_middle.cons y).trans ((ih.cons x |>.cons y).trans (.swap _ _ _))

theorem split_length {X : List I} (hm : Odd X.length) :
    (sources X).length + 1 = (sinks X).length := by
  induction X using List.twoStepInduction with
  | nil => simp at hm
  | singleton => rfl
  | cons_cons x y X ih _ =>
    obtain ⟨n,hn⟩ := hm
    simp only [List.length_cons] at hn
    have h := ih ⟨n-1,by omega⟩
    simp only [sources,sinks,List.length_cons]
    omega

def starts (a b : I) (X P : List I) : List I := a::b::(sources X ++ sources X ++ P)

def ends (X N : List I) : List I := sinks X ++ sinks X ++ N

variable [DecidableEq I] [Fintype I]

theorem through_mono (X : List I) (a b : I) {f g : B → ℝ} (h : f ≤ g) :
    through X a b f ≤ through X a b g :=
  fun _ => read_mono fun t w _ => mul_le_mul_of_nonneg_left (h w) (ways_nonneg X t)

theorem through_link {X : List I} (h : X.Nodup) (a b c d : I) (f : B → ℝ) :
    through X a b (link c d f) = link c d (through X a b f) := by
  induction X generalizing a with
  | nil => rw [through_nil,through_nil,link_comm]
  | cons x X ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    rw [through_cons hx,through_cons hx,ih ht,link_comm]

private theorem through_append {X : List I} {x : I} (h : X.Nodup) (hx : x ∉ X)
    (a b : I) (f : B → ℝ) : through (X++[x]) a b f = through X a x (link x b f) := by
  induction X generalizing a with
  | nil => rw [List.nil_append, through_cons (by simp), through_nil, through_nil]
  | cons y Y ih =>
    obtain ⟨hy,ht⟩ := List.nodup_cons.mp h
    have hn : y ∉ Y++[x] := by simp only [List.mem_append,List.mem_singleton]; grind
    rw [List.cons_append,through_cons hn,through_cons hy,ih ht (by simp_all)]

theorem through_reverse {X : List I} (h : X.Nodup) (a b : I) (f : B → ℝ) :
    through X.reverse a b f = through X b a f := by
  induction X generalizing a b f with
  | nil => rw [List.reverse_nil,through_nil,through_nil,link_reverse]
  | cons x X ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    rw [List.reverse_cons,through_append (by simpa using ht) (by simpa using hx),
      ih ht,through_cons hx,through_link ht,link_reverse x b]

theorem through_le {X : List I} (h : X.Nodup) (hm : Odd X.length) (a b : I)
    (P N : List I) :
    through X a b (full P N) ≤ full (starts a b X P) (ends X N) := by
  induction X using List.twoStepInduction generalizing a with
  | nil => simp at hm
  | singleton x =>
    rw [through_cons (by simp),through_nil,link_reverse x b]
    exact (link_mono _ _ (link_le b x P N)).trans (link_le a x _ _)
  | cons_cons x y X ih _ =>
    obtain ⟨hx,hyX⟩ := List.nodup_cons.mp h
    obtain ⟨hy,ht⟩ := List.nodup_cons.mp hyX
    obtain ⟨n,hn⟩ := hm
    simp only [List.length_cons] at hn
    have hu := ih ht ⟨n-1,by omega⟩ y
    rw [through_cons hx,through_cons hy,link_reverse x y]
    have hp : (a::y::starts y b X P).Perm (starts a b (x::y::X) P) := by
      apply List.perm_iff_count.mpr
      intro i
      simp only [starts,sources,List.count_append,List.count_cons]
      omega
    have hq : (x::x::ends X N).Perm (ends (x::y::X) N) := by
      apply List.perm_iff_count.mpr
      intro i
      simp only [ends,sinks,List.count_append,List.count_cons]
      omega
    rw [← full_perm hp hq]
    exact (link_mono _ _ ((link_mono _ _ hu).trans (link_le y x _ _))).trans (link_le a x _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail
end
