module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Convergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choice of an intermediate analytic parameter. At order n+1 the
single inverse gap costs at most a constant times n+1, which is paid
by the factorial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Scale

theorem gap {b M L : ℝ} (hb : 0 < b) (hm : 0 < M) (hl : 0 < L) (n : ℕ) :
    let K := 2 * L * M * Real.exp 1
    ∃ a ∈ Set.Ioo 0 b, L * (M / (b-a)) * (K/a)^n ≤ (n+1:ℝ) * (K/b)^(n+1) := by
  intro K
  let t := (n:ℝ)+1
  let a := b*t/(t+1)
  have ht : 1 ≤ t := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have ha : 0 < a := by unfold a; positivity
  have he : b-a = b/(t+1) := by unfold a; field_simp; ring
  have hab : a < b := sub_pos.mp (by rw [he]; positivity)
  have hK : 0 < K := by unfold K; positivity
  have hk : K/a = (1/t+1) * (K/b) := by unfold a; field_simp; ring
  have hp : (1/t+1)^n ≤ Real.exp 1 := by
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1/t)) n).trans ?_
    rw [← Real.exp_natCast_mul,Real.exp_le_exp,mul_one_div,div_le_iff₀ ht0,one_mul]
    exact le_add_of_nonneg_right zero_le_one
  refine ⟨a,⟨ha,hab⟩,?_⟩
  rw [he,hk,mul_pow]
  calc
    _ ≤ L * (M / (b/(t+1))) * (Real.exp 1 * (K/b)^n) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity))
        (by positivity)
    _ = (t+1) * (L*M*Real.exp 1/b*(K/b)^n) := by field_simp
    _ ≤ (2*t) * (L*M*Real.exp 1/b*(K/b)^n) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [pow_succ]; unfold K t; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Scale
end

/-! Ordered blocks in a directional derivative of a composition.
The first block is any nonempty subset of the letters. Iterating this
choice gives exactly the ordered partitions. The outside coefficient
is the derivative divided by its factorial. No symmetry of the letters
of a word is required. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Scale

open Finset

variable {ι X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]

abbrev FieldWord (ι X : Type) := ∀ n : ℕ, (Fin n → ι) → X

abbrev Block {n : ℕ} (j : Fin (n+1)) :=
  ↥(powersetCard (j.val+1) (univ : Finset (Fin (n+1))))

variable {n : ℕ} {j : Fin (n+1)}

theorem block_card (j : Fin (n+1)) : Fintype.card (Block j) = (n+1).choose (j.val+1) := by
  have h : Fintype.card (Block j) =
      (powersetCard (j.val+1) (univ : Finset (Fin (n+1)))).card := Fintype.card_coe _
  rw [h,card_powersetCard,card_univ,Fintype.card_fin]

def chosen (s : Block j) (w : Fin (n+1) → ι) : Fin (j.val+1) → ι :=
  w ∘ s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2

def rest (s : Block j) (w : Fin (n+1) → ι) : Fin (n-j.val) → ι :=
  w ∘ (s.valᶜ).orderEmbOfFin (by
    rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp s.property).2,Nat.succ_sub_succ_eq_sub])

def expand (v : FieldWord ι X) : (n : ℕ) → (Fin n → ι) → (List X → Y) → Y
  | 0, _, g => g []
  | n+1, w, g => ∑ j : Fin (n+1), ∑ s : Block j,
      expand v (n-j.val) (rest s w) (fun t => g (v _ (chosen s w) :: t))
termination_by n => n
decreasing_by omega

def weight (L : ℝ) : List X → ℝ
  | [] => 1
  | x :: xs => L * ‖x‖ * weight L xs

theorem factorial_block (j : Fin (n+1)) :
    (Fintype.card (Block j) : ℝ) * (j.val+1).factorial * (n-j.val).factorial =
      (n+1).factorial := by
  rw [block_card]
  have h := Nat.choose_mul_factorial_mul_factorial (show j.val+1 ≤ n+1 by omega)
  rw [Nat.succ_sub_succ_eq_sub] at h
  exact_mod_cast h

theorem expansion_bound {L C R : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (v : FieldWord ι X) (g : List X → Y) (hg : ∀ t, ‖g t‖ ≤ C * weight L t)
    (n : ℕ) (hv : ∀ m < n, ∀ w, L * ‖v (m+1) w‖ ≤
      (m+1).factorial * R^(m+1) * catalan m) (w : Fin n → ι) :
    ‖expand v n w g‖ ≤ C * n.factorial * R^n * catalan n := by
  induction n using Nat.strong_induction_on generalizing g C with
  | ind n ih =>
    cases n with
    | zero => simpa [expand,weight] using hg []
    | succ n =>
      rw [expand,catalan_succ,Nat.cast_sum,Finset.mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      let b := C * ((j.val+1).factorial * R^(j.val+1) * catalan j.val)
      have hb : 0 ≤ b := by unfold b; positivity
      calc
        _ ≤ ∑ _s : Block j, b * (n-j.val).factorial * R^(n-j.val) * catalan (n-j.val) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
          apply ih (n-j.val) (by omega) hb _ _ (fun m hm => hv m (by omega)) (rest s w)
          intro t
          have ht : 0 ≤ weight L t := by
            induction t with
            | nil => rw [weight]; exact zero_le_one
            | cons _ _ h => rw [weight]; exact mul_nonneg (by positivity) h
          refine (hg _).trans ?_
          rw [weight,← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hv j.val j.isLt _) hC) ht
        _ = _ := by
          rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
          unfold b
          calc
            _ = C * ((Fintype.card (Block j) : ℝ) * (j.val+1).factorial *
                (n-j.val).factorial) * (R^(j.val+1)*R^(n-j.val)) *
                ((catalan j.val:ℝ)*catalan (n-j.val)) := by ring
            _ = _ := by rw [factorial_block,← pow_add,show j.val+1+(n-j.val)=n+1 by omega]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Scale
end

/-! A single inverse gap in the Taylor coefficients of the insertion
fields yields factorial growth of the iterated scalar observations.
The computation uses directional words, so no integration of a
control or convergence of the unknown trajectory is assumed. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Scale

open Selection.Terminal Selection.Branch

variable {ι α : Type} {T : Observation ι α}

/-- For each scalar readout, normalize its interval of spaces to
(0,1]. The input tensors are Taylor coefficients (divided derivatives).
State derivatives are ordinary, unnormalized directional derivatives. -/
def OneLoss (T : Observation ι α) : Prop :=
  ∀ z : α, ∃ (X : ℝ → Type) (_ : ∀ s, NormedAddCommGroup (X s))
    (v : ∀ s, FieldWord ι (X s)) (W : ∀ a b, ι → List (X a) → X b)
    (g : List (X 1) → ℂ) (L M B : ℝ), 0 < L ∧ 0 < M ∧ 0 < B ∧
    (∀ a b, 0 < a → a < b → b ≤ 1 → ∀ i t, ‖W a b i t‖ ≤ M/(b-a) * weight L t) ∧
    (∀ a b, 0 < a → a < b → b ≤ 1 → ∀ n (w : Fin (n+1) → ι),
      v b (n+1) w = expand (v a) n (fun i => w i.succ) (W a b (w 0))) ∧
    (∀ t, ‖g t‖ ≤ B * weight L t) ∧
    ∀ n (w : Fin n → ι), T.seed ((List.ofFn w).foldl T.shift z) = expand (v 1) n w g

theorem state_bound {X : ℝ → Type} [∀ s, NormedAddCommGroup (X s)]
    (v : ∀ s, FieldWord ι (X s)) (W : ∀ a b, ι → List (X a) → X b)
    {L M : ℝ} (hl : 0 < L) (hm : 0 < M)
    (hw : ∀ a b, 0 < a → a < b → b ≤ 1 → ∀ i t, ‖W a b i t‖ ≤ M/(b-a) * weight L t)
    (hv : ∀ a b, 0 < a → a < b → b ≤ 1 → ∀ n (w : Fin (n+1) → ι),
      v b (n+1) w = expand (v a) n (fun i => w i.succ) (W a b (w 0)))
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (n : ℕ) (w : Fin (n+1) → ι) :
    let K := 2*L*M*Real.exp 1
    L * ‖v b (n+1) w‖ ≤ (n+1).factorial * (K/b)^(n+1) * catalan n := by
  intro K
  have hk : 0 < K := by unfold K; positivity
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    obtain ⟨a,⟨ha,hab⟩,he⟩ := gap hb hm hl n
    have hα := hab.le.trans hb'
    have hs := expansion_bound hl.le (div_pos hm (sub_pos.mpr hab)).le
      (div_pos hk ha).le (v a) (W a b (w 0)) (hw a b ha hab hb' _) n
      (fun m h => ih m h ha hα) (fun i => w i.succ)
    rw [hv a b ha hab hb']
    refine (mul_le_mul_of_nonneg_left hs hl.le).trans ?_
    calc
      _ = (L * (M/(b-a)) * (K/a)^n) * (n.factorial * (catalan n : ℝ)) := by ring
      _ ≤ ((n+1:ℝ) * (K/b)^(n+1)) * (n.factorial * (catalan n : ℝ)) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]; ring

theorem OneLoss.growth (h : OneLoss T) : Growth T := by
  intro z
  obtain ⟨X,_,v,W,g,L,M,B,hl,hm,hb,hw,hv,hg,ht⟩ := h z
  let K := 2*L*M*Real.exp 1
  have hk : 0 < K := by unfold K; positivity
  let A := max B (4*K)
  have ha : 0 < A := lt_max_of_lt_left hb
  refine ⟨A,ha,fun w => ?_⟩
  have he := ht w.length w.get
  rw [List.ofFn_get] at he
  have hs (n : ℕ) (u : Fin (n+1) → ι) :
      L * ‖v 1 (n+1) u‖ ≤ (n+1).factorial * K^(n+1) * catalan n := by
    simpa only [div_one] using state_bound v W hl hm hw hv one_pos le_rfl n u
  rw [he]
  refine (expansion_bound hl.le hb.le hk.le (v 1) g hg w.length (fun n _ => hs n) w.get).trans ?_
  have hc (n) : (catalan n:ℝ) ≤ (4:ℝ)^n := by
    have hn : catalan n ≤ 4^n := by
      rw [catalan_eq_centralBinom_div]
      exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow _)
    exact_mod_cast hn
  calc
    _ ≤ B * w.length.factorial * K^w.length * 4^w.length :=
      mul_le_mul_of_nonneg_left (hc _) (by positivity)
    _ = B * (4*K)^w.length * w.length.factorial := by ring
    _ ≤ A * A^w.length * w.length.factorial := mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
        (by positivity) ha.le) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Scale
end
