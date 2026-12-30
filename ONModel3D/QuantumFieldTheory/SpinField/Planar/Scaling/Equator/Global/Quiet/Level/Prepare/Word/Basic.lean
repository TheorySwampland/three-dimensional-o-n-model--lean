module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Reach
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The largest reading of a vector by the unit ball of an algebra, and lists
of angles in increasing order within half a turn, with a common shift. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Filter Set
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : VonNeumannAlgebra H} {Ω v : H} {Y B : H →L[ℂ] H} {c : ℝ}

/-- The largest reading of v by the unit ball of N at Ω. -/
noncomputable def sight (N : VonNeumannAlgebra H) (Ω v : H) : ℝ :=
  ⨆ Y : {Y : H →L[ℂ] H // Y ∈ N ∧ ‖Y‖ ≤ 1}, ‖⟪v,Y.val Ω⟫_ℂ‖

theorem sight_bdd (N : VonNeumannAlgebra H) (Ω v : H) :
    BddAbove (range fun Y : {Y : H →L[ℂ] H // Y ∈ N ∧ ‖Y‖ ≤ 1} => ‖⟪v,Y.val Ω⟫_ℂ‖) := by
  refine ⟨‖v‖ * ‖Ω‖,?_⟩
  rintro _ ⟨Y,rfl⟩
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
  simpa only [one_mul] using Y.val.le_of_opNorm_le Y.property.2 Ω

theorem sight_nonneg (N : VonNeumannAlgebra H) (Ω v : H) : 0 ≤ sight N Ω v :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem le_sight (hY : Y ∈ N) (hc : ‖Y‖ ≤ c) : ‖⟪v,Y Ω⟫_ℂ‖ ≤ c * sight N Ω v := by
  rcases ((norm_nonneg Y).trans hc).eq_or_lt with h | h
  · rw [norm_le_zero_iff.mp (hc.trans h.symm.le), zero_apply, inner_zero_right, norm_zero, ← h, zero_mul]
  have hn : ‖((c⁻¹ : ℝ) : ℂ) • Y‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr h).le, inv_mul_le_iff₀ h, mul_one]
    exact hc
  have hs := le_ciSup (sight_bdd N Ω v) ⟨_,N.toStarSubalgebra.smul_mem hY _,hn⟩
  dsimp only at hs
  rw [smul_apply, inner_smul_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.mpr h).le, inv_mul_le_iff₀ h] at hs
  exact hs

theorem sight_star (hB : B ∈ N) (hc : ‖B‖ ≤ c) : sight N Ω (star B v) ≤ c * sight N Ω v := by
  have : Nonempty {Y : H →L[ℂ] H // Y ∈ N ∧ ‖Y‖ ≤ 1} := ⟨⟨0,zero_mem N,by simp⟩⟩
  refine ciSup_le fun Y => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  refine le_sight (Y := B * Y.val) (mul_mem hB Y.property.1) ((norm_mul_le _ _).trans ?_)
  exact (mul_le_mul hc Y.property.2 (norm_nonneg _) ((norm_nonneg B).trans hc)).trans_eq (mul_one c)

section List

variable {ι : Type*} {l : List (ℝ × ι)} {a b τ : ℝ}

/-- Angles in increasing order within half a turn. -/
def Ordered (l : List (ℝ × ι)) : Prop :=
  (∀ p ∈ l, p.1 ∈ Icc 0 Real.pi) ∧ l.Pairwise fun p q => p.1 ≤ q.1

/-- A common shift of the angles. -/
def shift (τ : ℝ) (l : List (ℝ × ι)) : List (ℝ × ι) := l.map fun p => (p.1+τ,p.2)

/-- The product of the bounds of a word. -/
def cost (c : ι → ℝ) (l : List (ℝ × ι)) : ℝ := (l.map fun p => c p.2).prod

theorem shift_shift (a b : ℝ) (l : List (ℝ × ι)) : shift a (shift b l) = shift (b+a) l := by
  rw [shift, shift, shift, List.map_map]
  exact List.map_congr_left fun p _ => Prod.ext (add_assoc _ _ _) rfl

theorem shift_zero (l : List (ℝ × ι)) : shift 0 l = l := by
  refine (List.map_congr_left (g := id) fun p _ => ?_).trans (List.map_id l)
  exact Prod.ext (add_zero _) rfl

theorem cost_shift (c : ι → ℝ) (τ : ℝ) (l : List (ℝ × ι)) : cost c (shift τ l) = cost c l := by
  rw [cost, cost, shift, List.map_map]
  rfl

theorem cost_nonneg {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (l : List (ℝ × ι)) : 0 ≤ cost c l :=
  List.prod_nonneg fun x hx => by
    obtain ⟨p,-,rfl⟩ := List.mem_map.mp hx
    exact hc _

theorem Ordered.shift (h : Ordered l) (hs : ∀ p ∈ l, p.1 + τ ∈ Icc 0 Real.pi) : Ordered (shift τ l) := by
  refine ⟨fun q hq => ?_,List.pairwise_map.mpr (h.2.imp fun hr => (add_le_add_iff_right τ).mpr hr)⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact hs p hp

/-- The two extreme shifts of a list, one with the first angle zero, the
other with the last angle at half a turn. -/
theorem exists_ends {α : ℝ} {i : ι} {m : List (ℝ × ι)} (hl : Ordered ((α,i) :: m)) :
    ∃ (β : ℝ) (k : ι) (n : List (ℝ × ι)), (α,i) :: m = n ++ [(β,k)] ∧ α ≤ β ∧ β ≤ Real.pi ∧
      Ordered (shift (-α) ((α,i) :: m)) ∧ Ordered (shift (Real.pi-β) ((α,i) :: m)) ∧
      n.length = m.length := by
  obtain ⟨n,⟨β,k⟩,he⟩ : ∃ n b, (α,i) :: m = n ++ [b] := by
    rcases List.eq_nil_or_concat' ((α,i) :: m) with h | ⟨n,b,h⟩
    · exact absurd h (List.cons_ne_nil _ _)
    · exact ⟨n,b,h⟩
  have hmin : ∀ p ∈ (α,i) :: m, α ≤ p.1 := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h
    · exact le_rfl
    · exact (List.pairwise_cons.mp hl.2).1 p h
  have hmax : ∀ p ∈ (α,i) :: m, p.1 ≤ β := fun p hp => by
    have h₂ := hl.2
    rw [he] at hp h₂
    rcases List.mem_append.mp hp with h | h
    · exact (List.pairwise_append.mp h₂).2.2 p h _ (List.mem_singleton_self _)
    · rw [List.mem_singleton.mp h]
  have hα := hl.1 _ (List.mem_cons_self (a := (α,i)) (l := m))
  have hβ := hl.1 (β,k) (by rw [he]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have hlen := congrArg List.length he
  rw [List.length_cons, List.length_append, List.length_singleton] at hlen
  refine ⟨β,k,n,he,hmax _ List.mem_cons_self,hβ.2,hl.shift fun p hp => ?_,hl.shift fun p hp => ?_,by omega⟩
  · have h₁ := hmin p hp
    have h₂ := (hl.1 p hp).2
    exact ⟨by linarith only [h₁],by linarith only [h₂,hα.1]⟩
  · have h₁ := hmax p hp
    have h₂ := (hl.1 p hp).1
    exact ⟨by linarith only [h₂,hβ.2],by linarith only [h₁]⟩

end List

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
