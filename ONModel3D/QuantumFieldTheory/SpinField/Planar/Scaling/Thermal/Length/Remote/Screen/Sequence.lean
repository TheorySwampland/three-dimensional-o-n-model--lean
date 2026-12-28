module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Trial

/-! Lay a row of disjoint blocks between two reserved margins.
A block with too few trials has strictly sublinear growth.
The selected blocks therefore occupy a positive fraction of
any sufficiently long interval ending at a peak. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open NonGaussian.Budget (Admissible Segment)
open Current.Twist.Row.Displace (separated)
open Current.Twist.Row.Jump (portionInner)

/-- Ordered short intervals for waves. The clock used by
Admissible is the exponent itself, recording every tick.
The separate trial list supplies the physical box estimates. -/
structure Sequence (β : Band) (l m k u v : ℕ) (J : List Segment) : Prop where
  admissible : Admissible (fun n => n) 0 k k 0 v J
  short : ∀ e ∈ J, e.long = false
  bottom : ∀ e ∈ J, u ≤ e.u
  enough : ∀ e ∈ J, ∃ L, trials β l e.u e.v L ∧ m ≤ L.length

variable {β : Band} {l m k u v d i j r : ℕ} {J : List Segment}

theorem empty (β : Band) (l m k u v : ℕ) : Sequence β l m k u v [] :=
  ⟨NonGaussian.Budget.admissible_nil,by simp,by simp,by simp⟩

theorem Sequence.window (h : Sequence β l m k u v J) (e : Segment) (he : e ∈ J) :
    ∃ L, separated L ∧ m ≤ L.length ∧ ∀ z ∈ L,
      e.u ≤ z.2 ∧ z.2+l ≤ z.1 ∧ z.1 ≤ e.v ∧ Inner β portionInner (2^z.1) := by
  obtain ⟨L,⟨hs,ht⟩,hm⟩ := h.enough e he
  exact ⟨L,hs,hm,ht⟩

theorem Sequence.width (h : Sequence β l m k u v J) (e : Segment) (he : e ∈ J) :
    e.u + k = e.v := by
  have hv := h.admissible.valid e he
  simp only [Segment.Valid,h.short e he,Bool.false_eq_true,ite_false] at hv
  exact hv.1

theorem Sequence.increase (h : Sequence β l m k u v J) :
    Sequence β l m k u (v+k) J :=
  ⟨h.admissible.mono (by omega),h.short,h.bottom,h.enough⟩

theorem Sequence.extend (h : Sequence β l m k u v J) (hu : u ≤ v)
    {L : List (ℕ × ℕ)} (ht : trials β l v (v+k) L) (hm : m ≤ L.length) :
    Sequence β l m k u (v+k) (⟨v,v+k,false⟩::J) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact List.forall_mem_cons.mpr ⟨le_rfl,h.increase.admissible.bounded⟩
  · refine List.forall_mem_cons.mpr ⟨?_,h.admissible.valid⟩
    simp only [Segment.Valid,Bool.false_eq_true,ite_false]
    refine ⟨trivial,?_⟩
    intro n hn
    linarith only [show (n:ℝ) ≤ ↑(v+k) from Nat.cast_le.mpr hn]
  · refine List.pairwise_cons.mpr ⟨?_,h.admissible.ordered⟩
    intro e he
    exact ⟨h.admissible.bounded e he,fun _ _ => (Nat.add_zero _).trans_le (h.admissible.bounded e he)⟩
  · exact List.forall_mem_cons.mpr ⟨rfl,h.short⟩
  · exact List.forall_mem_cons.mpr ⟨hu,h.bottom⟩
  · exact List.forall_mem_cons.mpr ⟨⟨L,ht,hm⟩,h.enough⟩

theorem Sequence.length (h : Sequence β l m k u v J) (hu : u ≤ v) (hk : 1 ≤ k) :
    u + J.length ≤ v := by
  induction J generalizing v with
  | nil => simpa using hu
  | cons e J ih =>
    have hh : Sequence β l m k u e.u J := ⟨h.admissible.tail,
      (List.forall_mem_cons.mp h.short).2,(List.forall_mem_cons.mp h.bottom).2,
      (List.forall_mem_cons.mp h.enough).2⟩
    have h₁ := ih hh (h.bottom e List.mem_cons_self)
    have h₂ := h.width e List.mem_cons_self
    have h₃ := h.admissible.bounded e List.mem_cons_self
    rw [List.length_cons]
    omega

private theorem square {a b : ℕ} (h : pair β a ≤ (2:ℝ)^d * pair β b) :
    pair β a ^ 2 ≤ (2:ℝ)^(2*d) * pair β b ^ 2 := by
  rw [mul_comm 2 d,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (pair_pos β a).le h _

private theorem chain {a b c d e f : ℕ}
    (h₁ : pair β a ^ 2 ≤ (2:ℝ)^d * pair β b ^ 2)
    (h₂ : pair β b ^ 2 ≤ (2:ℝ)^e * pair β c ^ 2) (h : d + e ≤ f) :
    pair β a ^ 2 ≤ (2:ℝ)^f * pair β c ^ 2 := by
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_)
  rw [← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h) (sq_nonneg _)

theorem blocks (β : Band) (l m k u d : ℕ) (hk : 1 ≤ k) (h₀ : 2 * (price l * m) ≤ k) :
    ∃ J, Sequence β l m k u (u+d) J ∧
      pair β (u+d) ^ 2 ≤ (2:ℝ)^(3*d + 2*(height*k)*(J.length+1)) * pair β u ^ 2 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases lt_or_ge d k with hd|hd
    · refine ⟨[],empty ..,(square (pair_upper β u d)).trans ?_⟩
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two ?_) (sq_nonneg _)
      rw [List.length_nil,zero_add,mul_one]
      have h₁ := Nat.mul_le_mul_left height hd.le
      omega
    obtain ⟨r,rfl⟩ : ∃ r, d = r+k := ⟨d-k,by omega⟩
    obtain ⟨J,hJ,hb⟩ := ih r (by omega)
    obtain ⟨L,hL,hc⟩ := pack β l (u+r) k
    rw [← Nat.add_assoc u r k]
    rcases le_or_gt m L.length with hm|hm
    · refine ⟨⟨u+r,u+r+k,false⟩::J,hJ.extend (by omega) hL hm,
        chain (square (pair_upper β (u+r) k)) hb ?_⟩
      rw [List.length_cons,Nat.mul_succ (2*(height*k)) (J.length+1)]
      omega
    refine ⟨J,hJ.increase,chain (square hc) hb ?_⟩
    have h₁ := Nat.mul_le_mul_left (price l) (show L.length+1 ≤ m by omega)
    omega

def capacity (k : ℕ) := 2 * (height*k)

def reserve (k r : ℕ) := 4*height + 4*(height*r) + capacity k

private theorem compare {e : ℕ} (hp : Weak.Peak β (j+d))
    (he : pair β (j+d) ^ 2 ≤ (2:ℝ)^e * pair β j ^ 2) :
    4*d ≤ 4*height + e := by
  have hi := pow_le_pow_left₀ (mul_nonneg (by positivity) (pair_pos β j).le)
    (pair_peak hp) 2
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at hi
  have hv := hi.trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← mul_assoc,← pow_add] at hv
  have hh := (pow_le_pow_iff_right₀ (one_lt_two : (1:ℝ) < 2)).mp
    (le_of_mul_le_mul_right hv (pow_pos (pair_pos β j) _))
  omega

theorem schedule (hβ : Weak.Peak β i) (hk : 1 ≤ k) (h₀ : 2 * (price l * m) ≤ k)
    (hij : j+r+r ≤ i) :
    ∃ J, Sequence β l m k (j+r) (i-r) J ∧ J.length ≤ i-j ∧
      i-j ≤ reserve k r + capacity k * J.length := by
  let b := i-r-(j+r)
  obtain ⟨J,hJ,hc⟩ := blocks β l m k (j+r) b hk h₀
  have h₁ : j+r+b = i-r := by dsimp [b]; omega
  rw [h₁] at hJ hc
  refine ⟨J,hJ,?_,?_⟩
  · have h := hJ.length (by omega) hk
    omega
  have he := pair_upper β (i-r) r
  rw [Nat.sub_add_cancel (by omega : r ≤ i)] at he
  have h₂ := chain (square he) (chain hc (square (pair_upper β j r)) le_rfl) le_rfl
  rw [show i = j+(i-j) by omega] at h₂ hβ
  have h₃ := compare hβ h₂
  rw [Nat.mul_succ (2 * (height*k)) J.length] at h₃
  unfold reserve capacity
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
end
