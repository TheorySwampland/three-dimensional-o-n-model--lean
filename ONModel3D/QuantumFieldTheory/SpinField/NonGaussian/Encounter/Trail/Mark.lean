module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail.Cut

/-! The local mark of `large-charge/jointgate.md` (4). An incidence
count of 2r means r local pairings. One unordered pair of pairings is
selected uniformly, so every successful choice of one visit on each
trail has probability 1 / binom(r,2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail

open Bridge Bridge.Orientation Bridge.Loop Bridge.Arm

def chance (n : ℕ) : ℝ :=
  if 4 ≤ n then 2 / ((n:ℝ)/2 * ((n:ℝ)/2-1)) else 0

def growth (n : ℕ) : ℝ := ((n:ℝ)/2+1) * ((n:ℝ)/2+2)

theorem chance_nonneg (n : ℕ) : 0 ≤ chance n := by
  unfold chance
  split
  · rename_i h
    have hu : 4 ≤ (n:ℝ) := by exact_mod_cast h
    have : 0 < (n:ℝ)/2-1 := by linarith
    positivity
  · exact le_rfl

theorem growth_pos (n : ℕ) : 0 < growth n := by unfold growth; positivity

theorem chance_le {n i j : ℕ} (h : 2*(i+j) ≤ n) :
    chance n * ((i:ℝ)*j) ≤ 1 := by
  rw [chance]
  split
  · rename_i hn
    have hp : 4 ≤ (n:ℝ) := by exact_mod_cast hn
    have hi : 2*((i:ℝ)+j) ≤ n := by exact_mod_cast h
    have hv : 0 < (n:ℝ)/2 - 1 := by linarith
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    nlinarith only [sq_nonneg ((i:ℝ)-j), pow_le_pow_left₀ (by positivity) hi 2,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hp)]
  · simp

theorem chance_growth (n : ℕ) : chance n * growth n ≤ 12 := by
  rw [chance,growth]
  split
  · rename_i h
    have hu : 4 ≤ (n:ℝ) := by exact_mod_cast h
    have : 0 < (n:ℝ)/2-1 := by linarith
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [hu,sq_nonneg ((n:ℝ)-4)]
  · norm_num

theorem chance_growth_lower {n : ℕ} (hn : 4 ≤ n) : 2 ≤ chance n * growth n := by
  rw [chance,ite_eq_left hn,growth]
  have hu : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have : 0 < (n:ℝ)/2-1 := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

variable {I : Type} [DecidableEq I]
local notation "B" => List (I × I)

theorem capacity {a b c d : I} {t u : List I} {l r w : B} (ht : Route l a c t r) (hu : Route r d b u w) (x : I) :
    2*(t.count x + u.count x) ≤ incidence l [a,b,c,d] x := by
  have he : (incidence l [a,b,c,d] x : ℝ) =
      degree x w + 2*((t.count x : ℝ)+u.count x) := by
    rw [incidence,Nat.cast_add,degreeNat_cast,count_cast]
    simp only [multiplicity_cons,multiplicity_nil,Int.cast_add,Int.cast_zero]
    linarith only [ht.degree_eq x,hu.degree_eq x]
  have hl : 2*((t.count x : ℝ)+u.count x) ≤ incidence l [a,b,c,d] x :=
    (le_add_of_nonneg_left (degree_nonneg x w)).trans_eq he.symm
  exact_mod_cast hl

variable [Fintype I]

theorem slots_cut (l : B) (x : I) (P : List I) :
    slots l (x::x::x::x::P) = growth (incidence l P x) * slots l P := by
  rw [slots_grow,slots_grow,growth]
  have h : incidence l (x::x::P) x = incidence l P x + 2 := by simp [incidence]; omega
  rw [h,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem count_identity (l : B) (a b c d x : I) :
    pair l a b c d (fun t u => (t.count x : ℝ) * u.count x) =
      growth (incidence l [a,b,c,d] x) * orient l (collect a b c d x) / 24 := by
  have he : ([a,c,d,b] ++ [x,x,x,x]).Perm [x,x,x,x,a,b,c,d] :=
    List.perm_append_comm.trans ((List.perm_middle (a := b) (l₁ := [c,d])
      (l₂ := [])).cons a |>.append_left [x,x,x,x])
  have hq : labels [a,c,d,b] / labels [x,x,x,x] = collect a b c d x := by
    simp only [labels_cons,labels_nil,mul_one,collect]
    congr 1
    · ac_rfl
    · rw [show (4:ℕ) = 2+2 by decide,pow_add,sq]; ac_rfl
  have hp := slots_positive l [a,b,c,d]
  rw [pair_counts,full,slots_perm l he,slots_cut,hq]
  field_simp

theorem mark_point (l : B) (a b c d x : I) :
    let p := chance (incidence l [a,b,c,d] x)
    let h := pair l a b c d (fun t u => p * ((t.count x:ℝ) * u.count x))
    orient l (collect a b c d x) ≤ 12*h ∧ h ≤ orient l (collect a b c d x) / 2 := by
  dsimp only
  rw [pair_mul]
  let n := incidence l [a,b,c,d] x
  have hp := orient_nonneg l (collect a b c d x)
  by_cases hn : 4 ≤ n
  · rw [count_identity]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right (chance_growth_lower hn) hp]
    · linarith only [mul_le_mul_of_nonneg_right (chance_growth n) hp]
  have hz : pair l a b c d (fun t u => (t.count x:ℝ) * u.count x) = 0 := by
    rw [← pair_zero l a b c d]
    apply pair_congr
    intro t u r w ht hu
    have hc := capacity ht hu x
    unfold n at hn
    rcases (show t.count x = 0 ∨ u.count x = 0 by omega) with h|h <;> simp [h]
  have he := (count_identity l a b c d x).symm.trans hz
  have hv := (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (by norm_num))).resolve_left
    (growth_pos _).ne'
  simp only [hz,hv,mul_zero,zero_div,le_refl,and_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail
end
