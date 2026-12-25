module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Neutral

/-! Many labels of the other sign near each of several double labels, item 9 of decay-vanish.md,
section four. There are `M` labels with the coefficient `a / M` near a point, so the sum of the
coefficients is `a` and the sum of the products of two of them is `a ^ 2 (1 - 1 / M) / 2`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

/-- Labels of one sign with equal coefficients and with the ranks after `n`. -/
def ladder (M n : ℕ) (a : ℂ) (s : Bool) : List (ℂ × ℕ × Bool) :=
  (List.range M).map fun k => (a / M,n + k + 1,s)

/-- The labels near the points of a list. -/
def tower (M : ℕ) : ℕ → List (Space × ℂ) → List (ℂ × Cell)
  | _,[] => []
  | n,v :: l => column v.1 (ladder M n v.2 true) ++ tower M (n + M) l

/-- The negative double labels at the points of a list. -/
def poles (l : List (Space × ℂ)) : List Cell := l.map fun v => ⟨v.1,0,.double false⟩

/-- The double limit of the polynomial of the tower, `γ` is the coefficient times
`1 - 1 / M`. -/
def lift {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (γ : ℂ) :
    List (Space × ℂ) → List Cell → ℝ × ℕ → ℂ
  | [],T,q => (reading i j ν L T q : ℂ)
  | v :: l,T,q => lift i j ν L γ l (⟨v.1,0,.double false⟩ :: T) q +
      v.2 * lift i j ν L γ l (⟨v.1,0,.residue true false⟩ :: T) q +
        γ * v.2 ^ 2 * lift i j ν L γ l T q

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {L M n : ℕ}
  {T : List Cell} {l : List (Space × ℂ)} {a b : ℂ} {s : Bool} {K : List (ℂ × ℕ × Bool)}

theorem linear_equal (h : ∀ p ∈ K, p.1 = b ∧ p.2.2 = s) : linear s K = K.length * b := by
  induction K with
  | nil => simp [linear]
  | cons p K ih =>
    obtain ⟨h1,h2⟩ := h p List.mem_cons_self
    rw [linear_cons,ih fun q hq => h q (List.mem_cons_of_mem _ hq),ite_eq_left h2,h1,
      List.length_cons]
    push_cast
    ring

theorem square_equal (h : ∀ p ∈ K, p.1 = b ∧ p.2.2 = s) :
    square s K = b ^ 2 * (K.length * (K.length - 1) / 2) := by
  induction K with
  | nil => simp [square]
  | cons p K ih =>
    have h3 : ∀ q ∈ K, q.1 = b ∧ q.2.2 = s := fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨h1,h2⟩ := h p List.mem_cons_self
    rw [square,ih h3,linear_equal h3,ite_eq_left h2,h1,List.length_cons]
    push_cast
    ring

theorem linear_other (h : ∀ p ∈ K, p.2.2 = !s) : linear s K = 0 := by
  induction K with
  | nil => simp [linear]
  | cons p K ih =>
    rw [linear_cons,ih fun q hq => h q (List.mem_cons_of_mem _ hq),
      ite_eq_right (by rw [h p List.mem_cons_self]; simp),add_zero]

theorem ladder_mem {p : ℂ × ℕ × Bool} (hp : p ∈ ladder M n a s) :
    p.1 = a / M ∧ n < p.2.1 ∧ p.2.1 ≤ n + M ∧ p.2.2 = s := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
  have := List.mem_range.mp hk
  exact ⟨rfl,by dsimp only; omega,by dsimp only; omega,rfl⟩

theorem linear_ladder (hM : 0 < M) : linear s (ladder M n a s) = a := by
  rw [linear_equal (b := a / M) fun p hp => ⟨(ladder_mem hp).1,(ladder_mem hp).2.2.2⟩]
  simp only [ladder,List.length_map,List.length_range]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')

theorem linear_ladder_other : linear (!s) (ladder M n a s) = 0 :=
  linear_other fun p hp => by rw [(ladder_mem hp).2.2.2,Bool.not_not]

theorem square_ladder (hM : 0 < M) : 2 * square s (ladder M n a s) = (1 - 1 / M) * a ^ 2 := by
  have h0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [square_equal (b := a / M) fun p hp => ⟨(ladder_mem hp).1,(ladder_mem hp).2.2.2⟩]
  simp only [ladder,List.length_map,List.length_range]
  field_simp

theorem tower_mem {p : ℂ × Cell} (hp : p ∈ tower M n l) : n < p.2.rank ∧
    (∃ t, p.2.kind = .single t) ∧ ∃ v ∈ l, p.2.base = v.1 ∧ p.1 = v.2 / M := by
  induction l generalizing n with
  | nil => simp [tower] at hp
  | cons v l ih =>
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
      have h1 := ladder_mem hr
      exact ⟨h1.2.1,⟨_,rfl⟩,v,List.mem_cons_self,rfl,h1.1⟩
    · obtain ⟨h1,h2,w,hw,h3⟩ := ih hp
      exact ⟨by omega,h2,w,List.mem_cons_of_mem _ hw,h3⟩

theorem ladder_pairwise (M n : ℕ) (a : ℂ) (s : Bool) :
    (ladder M n a s).Pairwise fun p q => p.2.1 ≠ q.2.1 := by
  refine List.pairwise_map.mpr (List.nodup_range.imp fun {k m} h => ?_)
  dsimp only
  omega

/-- A column before a tower has different ranks. -/
theorem rank_pairwise {S : List (ℂ × Cell)} (c : Space)
    (hS : (cells S).Pairwise fun x y => x.rank ≠ y.rank) (h : ∀ p ∈ S, n + M < p.2.rank) :
    (cells (column c (ladder M n a s) ++ S)).Pairwise fun x y => x.rank ≠ y.rank := by
  rw [cells,List.map_append]
  refine List.pairwise_append.mpr ⟨?_,hS,fun x hx y hy => ?_⟩
  · simp only [column,List.map_map]
    exact List.pairwise_map.mpr (ladder_pairwise M n a s)
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    have h1 := (ladder_mem hr).2.2.1
    have h2 := h u hu
    dsimp only
    omega

theorem tower_pairwise (M n : ℕ) (l : List (Space × ℂ)) :
    (cells (tower M n l)).Pairwise fun x y => x.rank ≠ y.rank := by
  induction l generalizing n with
  | nil => exact List.Pairwise.nil
  | cons v l ih => exact rank_pairwise v.1 (ih _) fun p hp => (tower_mem hp).1

variable (H : Rule i j ν)

include H in
/-- The double limit of the polynomial of a tower. -/
theorem tower_limit (hM : 0 < M)
    (h : Good L (cells (tower M n l) ++ (poles l ++ T))) :
    Tendsto (fun x => gen i j ν L (tower M n l) (poles l ++ T) x -
      lift i j ν L ((1 - 1 / M) * coefficient i j ν x.2) l T x) near (𝓝 0) := by
  induction l generalizing n T with
  | nil => simp [tower,poles,lift,gen]
  | cons v l ih =>
    have h' : Good L (cells (column v.1 (ladder M n v.2 true) ++ tower M (n + M) l) ++
        ⟨v.1,0,.double false⟩ :: (poles l ++ T)) := h
    have h1 := column_double H h' (fun p hp => by have := (ladder_mem hp).2.1; omega)
      fun p hp => by have := (tower_mem hp).1; omega
    have h2 : Good L (cells (tower M (n + M) l) ++ ⟨v.1,0,.double false⟩ :: (poles l ++ T)) := by
      refine h'.sub ?_
      rw [show cells (column v.1 (ladder M n v.2 true) ++ tower M (n + M) l) =
        cells (column v.1 (ladder M n v.2 true)) ++ cells (tower M (n + M) l) from
          List.map_append,List.append_assoc]
      exact List.sublist_append_right _ _
    have hp (κ : Kind) : (⟨v.1,0,κ⟩ :: (poles l ++ T)).Perm (poles l ++ ⟨v.1,0,κ⟩ :: T) :=
      List.perm_middle.symm
    have h3 (κ : Kind) : Good L (cells (tower M (n + M) l) ++ ⟨v.1,0,κ⟩ :: (poles l ++ T)) :=
      ((h2.perm (perm_cells _ _ _).symm).change rfl κ).perm (perm_cells _ _ _)
    have h4 (κ : Kind) := ih (T := ⟨v.1,0,κ⟩ :: T) ((h3 κ).perm ((hp κ).append_left _))
    have h5 := ih (T := T) h2.drop
    have h6 := mul_small ((const_tame ((1 - 1 / M) * v.2 ^ 2)).mul
      (coefficient_tame H.positive).ofReal) h5
    have h7 := ((h1.add (h4 (.double false))).add (((h4 (.residue true false)).const_mul
      v.2).trans_eq (by rw [mul_zero]))).add h6
    rw [add_zero,add_zero,add_zero] at h7
    refine h7.congr fun x => ?_
    rw [show gen i j ν L (tower M n (v :: l)) (poles (v :: l) ++ T) x =
      gen i j ν L (column v.1 (ladder M n v.2 true) ++ tower M (n + M) l)
        (⟨v.1,0,.double false⟩ :: (poles l ++ T)) x from rfl,
      show linear false (ladder M n v.2 true) = 0 from linear_ladder_other (s := true)]
    simp only [Bool.not_false,linear_ladder hM,lift]
    rw [gen_perm (S := tower M (n + M) l) (hp (.double false)),
      gen_perm (S := tower M (n + M) l) (hp (.residue true false))]
    linear_combination (-(coefficient i j ν x.2 : ℂ) * gen i j ν L (tower M (n + M) l)
      (poles l ++ T) x) * square_ladder (n := n) (a := v.2) (s := true) hM

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
