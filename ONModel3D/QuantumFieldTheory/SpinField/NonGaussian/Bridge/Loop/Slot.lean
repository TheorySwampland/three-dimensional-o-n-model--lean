module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop.Split

/-! Cancel the local pairing denominators before separating the two
lists. A site of degree `2m` with labels included has `m!` pairings for
every balanced orientation. We extend the recursion by two to odd
degrees to manipulate lists that have no balanced orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop

open Bridge.Orientation

variable {I : Type} [DecidableEq I]
local notation "B" => List (I × I)

/-- Removing a departure from `a` to `x` removes exactly their two incidences. -/
def Deletes (l w : B) (a x : I) : Prop :=
  ∀ v, degreeNat v l = degreeNat v w + (if a = v then 1 else 0) + (if x = v then 1 else 0)

theorem Deletes.cons {l w : B} {a x : I} (h : Deletes l w a x) (e : I × I) :
    Deletes (e::l) (e::w) a x := by
  obtain ⟨u,z⟩ := e
  intro v
  simp only [degreeNat,h v]
  omega

theorem depart_congr_del (a : I) (l : B) {f g : I → B → ℝ}
    (h : ∀ x w, w.length < l.length → Deletes l w a x → f x w = g x w) :
    depart a l f = depart a l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    have hu : (leg a u : ℝ) * f v l = (leg a u : ℝ) * g v l := by
      by_cases h' : u = a
      · subst u
        rw [h v l (Nat.lt_succ_self _) (fun _ => rfl)]
      · simp [leg,h']
    have hv : (leg a v : ℝ) * f u l = (leg a v : ℝ) * g u l := by
      by_cases h' : v = a
      · subst v
        rw [h u l (Nat.lt_succ_self _) (by intro i; rw [degreeNat]; omega)]
      · simp [leg,h']
    rw [depart,depart,hu,hv]
    congr 1
    exact ih fun x w hw hd => h x _ (Nat.succ_lt_succ hw) (hd.cons (u,v))

/-- The number of pairings on even degrees. -/
def halfFact : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => ((n:ℝ) + 2) / 2 * halfFact n

theorem halfFact_pos : ∀ n, 0 < halfFact n
  | 0 => zero_lt_one
  | 1 => zero_lt_one
  | n+2 => mul_pos (by positivity) (halfFact_pos n)

theorem halfFact_even (n : ℕ) : halfFact (2*n) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp [halfFact]
  | succ n ih =>
    rw [Nat.mul_succ,halfFact,ih,Nat.factorial_succ]
    push_cast
    ring

def incidence (l : B) (ends : List I) (v : I) : ℕ := degreeNat v l + ends.count v

theorem incidence_pair (l : B) (a b v : I) :
    incidence l [a,b] v =
      degreeNat v l + (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  simp only [incidence,List.count_cons,List.count_nil,beq_iff_eq]
  omega

theorem incidence_head (l : B) (a b : I) :
    (incidence l [a,b] a : ℝ) = degree a l + 1 + leg a b := by
  rw [incidence_pair,Nat.cast_add,Nat.cast_add,degreeNat_cast]
  by_cases h : b = a <;> simp [leg,h]

variable [Fintype I]

def slots (l : B) (ends : List I) : ℝ := ∏ v, halfFact (incidence l ends v)

theorem slots_positive (l : B) (ends : List I) : 0 < slots l ends :=
  Finset.prod_pos fun _ _ => halfFact_pos _

theorem slots_step {l w : B} (a b : I) (ends : List I)
    (h : ∀ v, incidence l [a,b] v = incidence w ends v + (if a = v then 2 else 0)) :
    slots l [a,b] = (degree a l + 1 + leg a b) / 2 * slots w ends := by
  let c := (degree a l + 1 + leg a b) / 2
  have h₁ (v : I) :
      halfFact (incidence l [a,b] v) = (if a = v then c else 1) * halfFact (incidence w ends v) := by
    rw [h v]
    by_cases hv : a = v
    · subst v
      have he := incidence_head l a b
      rw [h a,ite_eq_left rfl,Nat.cast_add,Nat.cast_ofNat] at he
      rw [ite_eq_left rfl,ite_eq_left rfl,halfFact,he]
    · rw [ite_eq_right hv,ite_eq_right hv,Nat.add_zero,one_mul]
  rw [slots]
  simp_rw [h₁]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq,ite_eq_left (Finset.mem_univ _)]
  rfl

theorem slots_stop (l : B) (a : I) :
    slots l [a,a] = (degree a l + 1 + leg a a) / 2 * slots l [] := by
  apply slots_step
  intro v
  by_cases h : a = v <;> simp [incidence,h]

theorem slots_move {l w : B} {a x : I} (h : Deletes l w a x) (b : I) :
    slots l [a,b] = (degree a l + 1 + leg a b) / 2 * slots w [x,b] := by
  apply slots_step
  intro v
  rw [incidence_pair,incidence_pair,h v]
  by_cases hv : a = v
  · simp only [ite_eq_left hv]
    omega
  · simp only [ite_eq_right hv]
    omega

theorem slots_start {l w : B} {a x : I} (h : Deletes l w a x) :
    slots l [] = slots w [x,a] := by
  refine Finset.prod_congr rfl fun v _ => congrArg halfFact ?_
  rw [incidence_pair,incidence,List.count_nil,Nat.add_zero,h v]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop
end
