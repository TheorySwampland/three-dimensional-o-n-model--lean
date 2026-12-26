module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Balance
public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Pair

/-! The two marked field ends in anisotropy/null (1). Rotating first in
the field plane and then in a third free direction identifies the marked
reading with exactly one triangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open LeeYang MvPolynomial
open FixedCenter.Large.Projection
open Stiffness.Slab (profile)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ} {l : Fin N}

/-- A third free axis in addition to the two used by the transverse current. -/
structure Extra (A : Frame N V E D) (l : Fin N) : Prop where
  il : A.i ≠ l
  jl : A.j ≠ l
  kl : A.k ≠ l
  free : ∀ x, A.w x l = 0

omit [Fintype V] in
theorem extra_exists (h5 : 5 ≤ N.val) : ∃ l, Extra A l := by
  obtain ⟨c,hc⟩ : ∃ c : Fin N, ∀ l, l ≠ c → ∀ x, A.w x l = 0 := by
    rcases A.background with h | ⟨c,a,_,_,_,_,_,_,h⟩
    · exact ⟨A.i, fun _ _ _ => by simp [h]⟩
    · exact ⟨c, fun l hl _ => by simp [h, profile, hl]⟩
  have hcard : ({A.i,A.j,A.k,c} : Finset (Fin N)).card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ) (s := {A.i,A.j,A.k,c}) (by simpa using lt_of_le_of_lt hcard h5)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact ⟨l, Ne.symm hl.1, Ne.symm hl.2.1, Ne.symm hl.2.2.1, hc _ hl.2.2.2⟩

omit [Fintype V] in
theorem Extra.site {A : Frame N V E D} (hl : Extra A l) (f : V → ℝ) (x : V) :
    (A.w + profile A.i f) x l = 0 := by
  simp [profile, hl.free, hl.il.symm]

/-- The three free axes carry the original background and the axial perturbation. -/
def extraGraph (hf : 0 ≤ f) (hl : Extra A l) : Triple N V E where
  u := A.u
  v := A.v
  J := A.J
  w := A.w + profile A.i f
  j := A.j
  k := A.k
  l := l
  jk := A.jk
  jl := hl.jl
  kl := hl.kl
  hj := Probe.free A f
  hk := free_k A f
  hl := hl.site f
  ferro := A.ferro
  nonneg := site_nonneg A hf

theorem to_field (f P : V → ℝ) :
    read A f (leg A.j P * leg A.j f) = read A f (leg A.i P) := by
  have h := ward (u := A.u) (v := A.v) (J := A.J) A.ij.symm (Probe.free A f)
    (along_i A f) (leg A.j P)
  rw [turn_leg_left A.ij.symm, map_neg, neg_inj] at h
  exact h.symm

/-- Two marked pairs, the first one of same sign. -/
def marked (i j k : Fin N) (P Q U W : V → ℝ) : Poly V N :=
  (leg i P * leg i Q - leg k P * leg k Q) * (leg j U * leg j W)

theorem marked_eq (hl : Extra A l) (f P Q U W : V → ℝ) :
    read A f (marked A.i A.j A.k P Q U W) =
      read A f (leg A.j U * leg A.j W * (leg A.k P * leg A.k f) * (leg l Q * leg l f)) := by
  let p := leg A.j U * leg A.j W
  have h := ward (u := A.u) (v := A.v) (J := A.J) A.ik.symm (free_k A f)
    (along_i A f) (leg A.k P * leg A.i Q * p)
  have ht : turn A.k A.i (leg A.k P * leg A.i Q * p) =
      -marked A.i A.j A.k P Q U W := by
    simp only [p, marked, Derivation.leibniz, smul_eq_mul, turn_leg_left A.ik.symm,
      turn_leg_right, turn_leg_other A.jk A.ij.symm]
    ring
  rw [ht, map_neg, neg_inj] at h
  have h' := ward (u := A.u) (v := A.v) (J := A.J) hl.il.symm (hl.site f)
    (along_i A f) (leg A.k P * leg l Q * p * leg A.k f)
  have ht' : turn l A.i (leg A.k P * leg l Q * p * leg A.k f) =
      -(leg A.k P * leg A.i Q * p * leg A.k f) := by
    simp only [p, Derivation.leibniz, smul_eq_mul, turn_leg_left hl.il.symm,
      turn_leg_other hl.kl A.ik.symm, turn_leg_other hl.jl A.ij.symm]
    ring
  rw [ht', map_neg, neg_inj] at h'
  refine (h.trans h').trans (congrArg _ ?_)
  unfold p
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
