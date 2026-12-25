module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Definition

/-! The legs of the recursion placed on the lattice, twoplane/envelope.md (2), (3).
Every double centre has an auxiliary label at its own selected distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {ρ : ℝ}
  {I O : Type} [DecidableEq I] [DecidableEq O]

/-- The site of a leg. -/
def place (x : I → Site) (y : O → Site) (r : I → ℕ) : Leg I O → Site
  | .fix k => x k
  | .aux k => x k + axis (r k)
  | .free o => y o

/-- Admissible auxiliary distances for double centres at `x` with separations `d` and
weights `w` of the remaining labels at `y`. -/
structure Placed (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (ρ c L C : ℝ)
    (x : I → Site) (y : O → Site) (d r : I → ℕ) (w : O → ℝ) : Prop where
  choice : ∀ k, Choice i j ν ρ c L C (d k) (r k)
  between : ∀ k l, k ≠ l → d k ≤ radius (x k - x l)
  apart : ∀ k o, d k ≤ radius (y o - x k)
  weight : ∀ o, 0 ≤ w o
  single : ∀ o k, √(axial i j ν (radius (y o - x k) / 2)) ≤ w o
  double : ∀ o o', o ≠ o' → axial i j ν (radius (y o - y o')) ≤ w o * w o'

variable {c L C : ℝ} {x : I → Site} {y : O → Site} {d r : I → ℕ} {w : O → ℝ}

omit [DecidableEq I] [DecidableEq O] in
theorem radius_shift (a b : Site) (s : ℕ) : radius (a - b) ≤ radius (a - (b + axis s)) + s := by
  have h := radius_triangle a (b + axis s) b
  rwa [add_sub_cancel_left,radius_axis] at h

omit [DecidableEq I] [DecidableEq O] in
theorem radius_shift' (a b : Site) (s : ℕ) : radius (a - b) ≤ radius (a + axis s - b) + s := by
  rw [radius_comm a b,radius_comm (a + axis s) b]
  exact radius_shift b a s

private theorem root_le (p : Profile i j ν) {s t : ℕ} (hs : t ≤ s) :
    √(axial i j ν s) ≤ √(axial i j ν t) := Real.sqrt_le_sqrt (p.anti hs)

section Distance

variable (h : Placed i j ν ρ c L C x y d r w) (p : Profile i j ν)
include h p

omit [DecidableEq O] in
/-- A leg away from the centre `k`, seen from there. -/
theorem Placed.near_leg (k : I) {a : Leg I O} (ha : a ≠ .fix k) :
    r k ≤ radius (place x y r a - x k) ∧
      √(axial i j ν (radius (place x y r a - x k))) ≤
        near (fun k => axial i j ν (r k)) (fun k => √(axial i j ν (d k / 4))) w k a := by
  have hk := (h.choice k).high
  cases a with
  | fix l =>
    have hl : l ≠ k := fun e => ha (e ▸ rfl)
    have h₁ := h.between k l hl.symm
    have h₂ := h.between l k hl
    rw [radius_comm] at h₁
    exact ⟨by simp only [place]; omega,root_le p (by simp only [place]; omega)⟩
  | aux l =>
    by_cases hl : l = k
    · subst hl
      simp only [place,add_sub_cancel_left,radius_axis,near,ite_true,le_refl,and_self]
    have h₁ := h.between k l (Ne.symm hl)
    have h₂ := h.between l k hl
    rw [radius_comm] at h₁
    have h₃ := radius_shift' (x l) (x k) (r l)
    have h₄ := (h.choice l).high
    simp only [place,near,hl,ite_false]
    exact ⟨by omega,root_le p (by omega)⟩
  | free o =>
    have h₁ := h.apart k o
    refine ⟨by simp only [place]; omega,(root_le p ?_).trans (h.single o k)⟩
    exact Nat.div_le_self _ _

omit [DecidableEq I] [DecidableEq O] in
/-- Two legs at different centres. -/
theorem Placed.cross_leg {a b : Leg I O} (hab : centre a ≠ centre b) :
    axial i j ν (radius (place x y r b - place x y r a)) ≤
      price (fun k => √(axial i j ν (d k / 4))) w a *
        price (fun k => √(axial i j ν (d k / 4))) w b := by
  have two {s t t' : ℕ} (hs : t ≤ s) (hs' : t' ≤ s) :
      axial i j ν s ≤ √(axial i j ν t) * √(axial i j ν t') := by
    rw [← Real.mul_self_sqrt (p.pos s).le]
    exact mul_le_mul (root_le p hs) (root_le p hs') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have inner {k l : I} (hkl : k ≠ l) (s t : ℕ) (hs : s ≤ r k) (ht : t ≤ r l) :
      axial i j ν (radius (x l + axis t - (x k + axis s))) ≤
        √(axial i j ν (d k / 4)) * √(axial i j ν (d l / 4)) := by
    have h₁ := h.between k l hkl
    have h₂ := h.between l k hkl.symm
    rw [radius_comm] at h₁
    have h₃ := radius_shift' (x l) (x k) t
    have h₄ := radius_shift (x l + axis t) (x k) s
    have h₅ := (h.choice k).high
    have h₆ := (h.choice l).high
    exact two (by omega) (by omega)
  have outer (k : I) (o : O) (s : ℕ) (hs : s ≤ r k) :
      axial i j ν (radius (y o - (x k + axis s))) ≤ √(axial i j ν (d k / 4)) * w o := by
    have h₁ := h.apart k o
    have h₂ := radius_shift (y o) (x k) s
    have h₃ := (h.choice k).high
    exact (two (t := d k / 4) (t' := radius (y o - x k) / 2) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (h.single o k) (Real.sqrt_nonneg _))
  have hz (z : Site) : z + axis 0 = z := by simp [axis]
  cases a with
  | fix k =>
    cases b with
    | fix l => simpa only [hz,place,price] using inner (fun e => hab (by rw [e])) 0 0 (Nat.zero_le _) (Nat.zero_le _)
    | aux l => simpa only [hz,place,price] using inner (fun e => hab (congrArg Sum.inl e)) 0 (r l) (Nat.zero_le _) le_rfl
    | free o => simpa only [hz,place,price] using outer k o 0 (Nat.zero_le _)
  | aux k =>
    cases b with
    | fix l => simpa only [hz,place,price] using inner (fun e => hab (congrArg Sum.inl e)) (r k) 0 le_rfl (Nat.zero_le _)
    | aux l => exact inner (fun e => hab (by rw [e])) (r k) (r l) le_rfl le_rfl
    | free o => exact outer k o (r k) le_rfl
  | free o =>
    cases b with
    | fix l =>
      rw [radius_comm]
      simpa only [hz,place,price,mul_comm (w o)] using outer l o 0 (Nat.zero_le _)
    | aux l =>
      rw [radius_comm]
      simpa only [place,price,mul_comm (w o)] using outer l o (r l) le_rfl
    | free o' =>
      rw [radius_comm]
      exact h.double o o' fun e => hab (by rw [e])

end Distance

/-- The means of placed tables satisfy the input of the recursion. The constant does
not depend on the mass `L` of the auxiliary dipoles. -/
theorem weighted (e : Exchange i j ν) (q : Reflected i j ν) (p : Profile i j ν)
    (n : ℕ) (c : ℝ) : ∃ K : ℝ, ∀ {I O : Type} [DecidableEq I] [DecidableEq O]
      {L C : ℝ} {x : I → Site} {y : O → Site} {d r : I → ℕ} {w : O → ℝ},
      Placed i j ν ρ c L C x y d r w →
      Weighted (fun P M => table i j ν (P.map (place x y r)) (M.map (place x y r)))
        (fun k => axial i j ν (r k)) (fun k => √(axial i j ν (d k / 4)))
        (fun k => double i j ν (r k / 64)) w n K L := by
  obtain ⟨K₁,h₁⟩ := e.multiple n
  obtain ⟨K₂,h₂⟩ := e.pair n
  obtain ⟨K₃,h₃⟩ := q.chain c
  obtain ⟨K₄,h₄⟩ := q.mirror c
  let K := |K₁| + |K₂| + |K₃| + |K₄|
  have hK₁ : K₁ ≤ K := by unfold K; linarith [le_abs_self K₁,abs_nonneg K₂,abs_nonneg K₃,abs_nonneg K₄]
  have hK₂ : K₂ ≤ K := by unfold K; linarith [le_abs_self K₂,abs_nonneg K₁,abs_nonneg K₃,abs_nonneg K₄]
  have hK₃ : K₃ ≤ K := by unfold K; linarith [le_abs_self K₃,abs_nonneg K₁,abs_nonneg K₂,abs_nonneg K₄]
  have hK₄ : K₄ ≤ K := by unfold K; linarith [le_abs_self K₄,abs_nonneg K₁,abs_nonneg K₂,abs_nonneg K₃]
  refine ⟨K,fun {I O _ _ L C x y d r w} h => ?_⟩
  let F := fun P M : Multiset (Leg I O) =>
    table i j ν (P.map (place x y r)) (M.map (place x y r))
  have hF (P M) : 0 ≤ F P M := p.nonneg _ _
  have ratio (k : I) : axial i j ν (r k / 16) ≤ c * axial i j ν (r k) :=
    (p.anti (Nat.div_le_div_left (by norm_num) (by norm_num))).trans (h.choice k).ratio
  refine ⟨fun k => ⟨p.pos _,Real.sqrt_pos.mpr (p.pos _),(p.double_pos _).le⟩,h.weight,hF,
    fun P M => p.flip _ _,p.empty,fun P M hP => p.neutral _ _ (by simpa using hP),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro G E P M P' M' hc _ a ha
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK₁ (add_nonneg ?_ ?_))
    · have hh := h₁ (G.map (place x y r)) (E.map (place x y r)) (P.map (place x y r))
        (M.map (place x y r)) (P'.map (place x y r)) (M'.map (place x y r)) (place x y r a)
        (Multiset.mem_map_of_mem _ ha) (by simp only [Multiset.card_add,Multiset.card_map] at hc ⊢; omega)
      simp only [Multiset.map_map] at hh
      simp only [Multiset.map_add]
      refine hh.trans_eq (congrArg (K₁ * ·) (congrArg₂ (· + ·) ?_ ?_))
      · refine congrArg _ (Multiset.map_congr rfl fun b hb => ?_)
        simp only [Function.comp_apply,Multiset.map_cons,
          Multiset.map_erase_of_mem _ _ ha,Multiset.map_erase_of_mem _ _ hb]
      · refine congrArg _ (Multiset.map_congr rfl fun b hb => ?_)
        simp only [Function.comp_apply,Multiset.map_cons,
          Multiset.map_erase_of_mem _ _ ha,Multiset.map_erase_of_mem _ _ hb]
    all_goals
      refine Multiset.sum_nonneg fun t ht => ?_
      obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ht
      exact mul_nonneg (hF _ _) (hF _ _)
  · intro k P M hc
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK₂ (Multiset.sum_nonneg fun t ht => ?_))
    · have hh := h₂ (P.map (place x y r)) (M.map (place x y r)) (x k)
        (by simp only [Multiset.card_add,Multiset.card_map,Multiset.card_cons] at hc ⊢; omega)
      simp only [Multiset.map_map] at hh
      simp only [Multiset.map_cons]
      refine hh.trans_eq (congrArg (K₂ * ·) (congrArg _ (Multiset.map_congr rfl fun a ha => ?_)))
      simp only [Function.comp_apply,← Multiset.map_erase_of_mem _ _ ha,Multiset.map_map]
      refine congrArg _ (Multiset.map_congr rfl fun b hb => ?_)
      simp only [← Multiset.map_erase_of_mem _ _ hb,triple]
      rfl
    · obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp ht
      refine Multiset.sum_nonneg fun t ht => ?_
      obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ht
      exact mul_nonneg (hF _ _) (hF _ _)
  · intro k
    simp only [Multiset.map_singleton,p.one,place,add_sub_cancel_left,axial]
  · intro a b hab
    simp only [Multiset.map_singleton,p.one]
    exact (p.axis_le _).trans (h.cross_leg p hab)
  · intro k
    rw [Real.sq_sqrt (p.pos _).le]
    exact (h.choice k).mass
  · intro k a b ha hb
    obtain ⟨ha₁,ha₂⟩ := h.near_leg p k ha
    obtain ⟨hb₁,hb₂⟩ := h.near_leg p k hb
    have hB := (p.double_pos (r k / 64)).le
    change triple i j ν (x k) (place x y r a) (place x y r b) ≤ _
    refine (h₃ (r k) (h.choice k).low (ratio k) (x k) _ _ ha₁ hb₁).trans ?_
    rw [Real.sqrt_mul (p.pos _).le,mul_assoc (K * _)]
    have hz := (abs_nonneg K₃).trans (show |K₃| ≤ K by
      unfold K; linarith [abs_nonneg K₁,abs_nonneg K₂,abs_nonneg K₄])
    exact mul_le_mul (mul_le_mul_of_nonneg_right hK₃ hB)
      (mul_le_mul ha₂ hb₂ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans ha₂))
      (by positivity) (by positivity)
  · intro k l hkl
    have hk := (h.choice k).high
    have hl := (h.choice l).high
    have h₅ := h.between k l hkl
    have h₆ := h.between l k hkl.symm
    rw [radius_comm] at h₆
    refine (h₄ (r k) (r l) (h.choice k).low (h.choice l).low (ratio k) (ratio l) (x k) (x l)
      (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right hK₄ ?_)
    have := (p.double_pos (r k / 64)).le
    have := (p.double_pos (r l / 64)).le
    positivity

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
