module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling.SinglePlan

/-! The mark of a retained high label has been reset to the diagonal. Other marks have nonzero original coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position

open Finset

open Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {ρ u : ℕ} {c : Fin 3}

structure Base (A : Layout B f) (K W : ℕ) (r : Fin n → Fin B)
    (D : Finset (Tag f n)) (ξ : Tag f n → Site) (z : Tag f n → Mark) : Prop where
  domain : z ∈ sample (A.domain K r) D
  pin : ∀ a ∈ D, Box.index A.p W (z a).1 = ξ a
  support : ∀ a ∈ D, A.coeff r a (z a) ≠ 0 ∨ (z a).2.1 = (z a).1

theorem coarse_base (hz : z ∈ coarseBases A K W r ξ D S)
    (hv : (∏ a ∈ D, A.coeff r a (z a)) ≠ 0) : Base A K W r D ξ z := by
  obtain ⟨hd,hp⟩ := Resample.pinned_mem.1 (Resample.Chart.mem_bases.1 hz).1
  exact ⟨hd,hp,fun _ ha => .inl fun e => hv (prod_eq_zero ha e)⟩

theorem fine_base (hz : z ∈ fineBases A K W r ξ D F)
    (hv : (∏ a ∈ D, fixed A r F a (z a)) ≠ 0) : Base A K W r D ξ z := by
  obtain ⟨hd,hp⟩ := Resample.pinned_mem.1 (Resample.Chart.mem_bases.1 hz).1
  refine ⟨hd,hp,?_⟩
  intro a ha
  by_cases ht : a ∈ univ.map (left n F)
  · obtain ⟨l,_,rfl⟩ := mem_map.1 ht
    exact .inr (congrArg Prod.fst (fine_diag hz l))
  · left
    exact fun e => hv (prod_eq_zero ha (by rw [fixed,ite_eq_right ht,e]))

def point (z : Tag f n → Mark) (a : Tag f n) (t : Bool) := if t then (z a).1 else (z a).2.1

variable {a : Tag f n}

theorem Base.near (hz : Base A K W r D ξ z) (h : A.Good g W R k K ε b)
    (ha : a ∈ D) (t : Bool) (c : Fin 3) :
    |point z a t c - (z a).1 c| ≤
      if a ∈ A.except n then (⌈b⌉₊:ℤ)*W else (W:ℤ) := by
  have he : (0:ℤ) ≤ if a ∈ A.except n then (⌈b⌉₊:ℤ)*W else (W:ℤ) := by split <;> positivity
  cases t
  case true => simpa [point] using he
  rcases hz.support a ha with hn | hn
  case inr => simpa [point,hn] using he
  cases a with
  | inl l =>
    have hd := (cell_dist ((h.gram l).support _ _ hn) c).le
    refine hd.trans ?_
    by_cases hl : l ∈ A.T
    · rw [ite_eq_left (by simp [Layout.except,hl])]
      exact_mod_cast (show (A.c l:ℝ) ≤ (⌈b⌉₊:ℝ)*W from (h.exceptional l hl).2.1.trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil b) (by positivity)))
    · rw [ite_eq_right (by simp [Layout.except,hl])]
      exact Int.ofNat_le.2 ((h.ordinary l hl).2.1.trans
        ((h.layers.side_le _).trans (h.layers.depth _).2))
  | inr l =>
    have hn' : A.E (r l) (z (.inr l)).1 (z (.inr l)).2.1 ≠ 0 := left_ne_zero_of_mul hn
    have hd := cell_dist ((h.layers.projection h.shift.one_le (r l)).support _ _ hn') c
    rw [ite_eq_right (by simp [Layout.except])]
    exact hd.le.trans (Int.ofNat_le.2 ((h.layers.side_le _).trans (h.layers.depth _).2))

theorem Base.distance (hz : Base A K W r D ξ z) (h : A.Good g W R k K ε b)
    (hw : 1 ≤ W) (ha : a ∈ D) (t : Bool) (c : Fin 3) :
    |point z a t c - (axis A.p c + W * ξ a c)| ≤
      W + if a ∈ A.except n then (⌈b⌉₊:ℤ)*W else (W:ℤ) := by
  have hh := Box.index_dist A.p hw (z a).1 c
  rw [hz.pin a ha,Box.origin] at hh
  exact (abs_sub_le _ ((z a).1 c) _).trans (by rw [add_comm]; exact add_le_add hh.le (hz.near h ha t c))

theorem normal_eq (p : ℤ) (hc : c ≠ 0) : axis p c = 0 := by
  fin_cases c <;> simp_all [axis]

theorem tangent_eq (hc : c ≠ 0) (A : Layout B f) (r : Fin n → Fin B)
    (z : Tag f n → Mark) (a : Tag f n) (t : Bool) :
    place A.p (A.w ∘ r) z (a,t) c = point z a t c ∧
      rear A r z (a,t) c = point z a t c := by
  cases a <;> cases t <;> fin_cases c <;> simp_all [place,rear,point,slide,reflect]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position
end
