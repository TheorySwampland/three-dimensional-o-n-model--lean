module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved.Limit

/-! # The internal charge against both species of spectators

A stress tensor is a sum of pairs which are singlets under the internal
rotation. The variations of the two legs cancel, and the variations of
the other insertions converge with the same finite rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter Function
open scoped Topology ContDiff
open MeasureTheory Set QFTInfra.Theory.Symmetry

variable {ι : Type} [Fintype ι] {Δ Bj Bt : ℝ} {P : Current.Mixed}
  {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed} {n : ℕ} {s : Label} {p : Point 2} {r : ℝ}

/-- The outward component as a finite family of coefficients. -/
def outward (k : Fin 3) (_ N : Point 2) : ℝ := N k

theorem outward_continuous (k : Fin 3) :
    Continuous fun q : Point 2 × Point 2 => outward k q.1 q.2 :=
  (continuous_apply k).comp continuous_snd

/-- The infinitesimal rotation of the insertion at position i. -/
def turned (G : Mixed) (l : Fin n → Label) (x : Config 2 n) (i : Fin n) : ℝ :=
  G n (update l i (vary (l i))) x

/-- The charge inside the sphere acts on all enclosed insertions. -/
def Charge (G : Mixed) (n : ℕ) (l : Fin n → Label) : Prop :=
  ∀ x : Config 2 n, Injective x → ∀ (p : Point 2) (r : ℝ), 0 < r →
    (∀ i, radius (x i - p) ≠ r) →
      -((((2 : ℕ) : ℝ) + 1) / r) *
        (∫ y in {y : Point 2 | radius y < r}, density G Joint.current outward l x p r y) =
          ∑ i, if radius (x i - p) < r then turned G l x i else 0

theorem charge_permute (hs : IsSplit Δ Bj Bt P Q G) (l : Fin n → Label)
    (π : Equiv.Perm (Fin n)) (h : Charge G n (l ∘ π)) : Charge G n l := by
  intro x hx p r hr ha
  have hi : ∫ y in {y : Point 2 | radius y < r}, density G Joint.current outward l x p r y =
      ∫ y in {y : Point 2 | radius y < r},
        density G Joint.current outward (l ∘ π) (x ∘ π) p r y := by
    refine density_integral_congr fun N hN k => ?_
    have hp := hs.permutation (n+1) (Fin.cons (Joint.current k) l) _
      (sphere_injective hx hr ha hN) (lift π)
    rw [cons_lift, cons_lift] at hp
    exact hp.symm
  rw [hi, h _ (hx.comp π.injective) p r hr fun i => ha (π i), ← Equiv.sum_comp π fun i => if radius (x i - p) < r then turned G l x i else 0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : turned G (l ∘ π) (x ∘ π) i = turned G l x (π i) := by
    rw [turned, turned, ← hs.permutation n _ x hx π]
    congr 1
    rw [update_comp_equiv, Equiv.symm_apply_apply, comp_apply]
  rw [he, comp_apply]

/-- The variations of the two legs cancel in the sum over all pairs. -/
def Rule.Neutral (R : Rule ι) (G : Mixed) : Prop :=
  ∀ n (l : Fin n → Label) (h : ℝ) (x : Config 2 (n+1)),
    (∀ i, Injective (spread (h • R.direction i) x)) → ∑ i, R.weight i *
      (G (n+2) (Fin.cons (vary (spin (R.first i))) (Fin.cons (spin (R.second i)) l))
          (spread (h • R.direction i) x) +
        G (n+2) (Fin.cons (spin (R.first i)) (Fin.cons (vary (spin (R.second i))) l))
          (spread (h • R.direction i) x)) = 0

/-- A finite neutral rule transfers the charge to its limiting insertion. -/
theorem charge_split (hs : IsSplit Δ Bj Bt P Q G) {R : Rule ι} (hR : R.Splits G s)
    (hn : R.Neutral G) (hv : ∀ n (l : Fin n → Label) (x : Config 2 (n+1)), Injective x →
      G (n+1) (Fin.cons (vary s) l) x = 0)
    (l : Fin n → Label) (h : ∀ i, Charge G (n+2) (R.word i l)) :
    Charge G (n+1) (Fin.cons s l) := by
  intro x hx p r hr ha
  have hl := (density_limit (c := Joint.current) hs outward_continuous hR l hx hr ha).const_mul
    (-((((2 : ℕ) : ℝ) + 1) / r))
  refine tendsto_nhds_unique hl ?_
  have hz : turned G (Fin.cons s l) x 0 = 0 := by
    rw [turned, Fin.cons_zero, Fin.update_cons_zero]
    exact hv n l x hx
  have ht (k : Fin n) : turned G (Fin.cons s l) x k.succ =
      G (n+1) (Fin.cons s (update l k (vary (l k)))) x := by
    rw [turned, Fin.cons_succ, Fin.cons_update]
  rw [Fin.sum_univ_succ, hz, ite_self, zero_add]
  have hg : Tendsto (fun t => ∑ k : Fin n, if radius (x k.succ - p) < r then
      R.value G t (update l k (vary (l k))) x else 0) (𝓝[>] 0)
      (𝓝 (∑ k : Fin n, if radius (x k.succ - p) < r then turned G (Fin.cons s l) x k.succ
        else 0)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    split_ifs
    · rw [ht]
      exact (hR n (update l k (vary (l k))) [] {x} isCompact_singleton
        (by rintro _ rfl; exact hx)).tendsto_at (Set.mem_singleton x)
    · exact tendsto_const_nhds
  refine hg.congr' ?_
  filter_upwards [narrow_eventually R hx ha] with t hh
  have hi (i : ι) := h i _ (hh i).1 p r hr (hh i).2.1
  have hc : -((((2 : ℕ) : ℝ) + 1) / r) * (R.amplitude t * ∑ i, R.weight i *
      ∫ y in {y : Point 2 | radius y < r},
        density G Joint.current outward (R.word i l) (spread (t • R.direction i) x) p r y) =
      R.amplitude t * ∑ i, R.weight i * ∑ k,
        if radius (spread (t • R.direction i) x k - p) < r then
          turned G (R.word i l) (spread (t • R.direction i) x) k else 0 := by
    simp only [← hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hc]
  have hw (i : ι) : (∑ k, if radius (spread (t • R.direction i) x k - p) < r then
        turned G (R.word i l) (spread (t • R.direction i) x) k else 0) =
      (if radius (x 0 - p) < r then
        G (n+2) (Fin.cons (vary (spin (R.first i))) (Fin.cons (spin (R.second i)) l))
          (spread (t • R.direction i) x) +
        G (n+2) (Fin.cons (spin (R.first i)) (Fin.cons (vary (spin (R.second i))) l))
          (spread (t • R.direction i) x) else 0) +
      ∑ k : Fin n, if radius (x k.succ - p) < r then
        G (n+2) (R.word i (update l k (vary (l k)))) (spread (t • R.direction i) x) else 0 := by
    have h₀ : radius (spread (t • R.direction i) x 0 - p) < r ↔ radius (x 0 - p) < r :=
      (hh i).2.2.1
    have h₁ : radius (spread (t • R.direction i) x (Fin.succ 0) - p) < r ↔
        radius (x 0 - p) < r := (hh i).2.2.2
    have h₂ (k : Fin n) : spread (t • R.direction i) x k.succ.succ = x k.succ := rfl
    have e₀ : turned G (R.word i l) (spread (t • R.direction i) x) 0 =
        G (n+2) (Fin.cons (vary (spin (R.first i))) (Fin.cons (spin (R.second i)) l))
          (spread (t • R.direction i) x) := by
      rw [turned, Rule.word, Fin.cons_zero, Fin.update_cons_zero]
    have e₁ : turned G (R.word i l) (spread (t • R.direction i) x) (Fin.succ 0) =
        G (n+2) (Fin.cons (spin (R.first i)) (Fin.cons (vary (spin (R.second i))) l))
          (spread (t • R.direction i) x) := by
      rw [turned, Rule.word, Fin.cons_succ, Fin.cons_zero, ← Fin.cons_update,
        Fin.update_cons_zero]
    have e₂ (k : Fin n) : turned G (R.word i l) (spread (t • R.direction i) x) k.succ.succ =
        G (n+2) (R.word i (update l k (vary (l k)))) (spread (t • R.direction i) x) := by
      rw [turned, Rule.word, Fin.cons_succ, Fin.cons_succ, ← Fin.cons_update,
        ← Fin.cons_update, Rule.word]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [h₀, h₁, h₂, e₀, e₁, e₂]
    rw [← add_assoc]
    congr 1
    split_ifs
    · rfl
    · exact add_zero 0
  simp only [hw, mul_add, Finset.sum_add_distrib]
  have hf : ∑ i, R.weight i * (if radius (x 0 - p) < r then
        G (n+2) (Fin.cons (vary (spin (R.first i))) (Fin.cons (spin (R.second i)) l))
          (spread (t • R.direction i) x) +
        G (n+2) (Fin.cons (spin (R.first i)) (Fin.cons (vary (spin (R.second i))) l))
          (spread (t • R.direction i) x) else 0) = 0 := by
    by_cases hb : radius (x 0 - p) < r
    · simp only [hb, ite_true]
      exact hn n l t x fun i => (hh i).1
    · simp only [hb, ite_false, mul_zero, Finset.sum_const_zero]
  rw [hf, mul_zero, zero_add]
  simp only [Finset.mul_sum, Rule.value]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rfl
  · simp only [mul_zero, Finset.sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved
end
