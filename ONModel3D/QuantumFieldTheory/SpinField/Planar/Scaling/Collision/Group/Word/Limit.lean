module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Definition

/-! The neutral-group comparison passes through arbitrary label maps,
a common nonnegative unit for both signs, and pointwise limits.
When both crossing sums vanish the two groups factor exactly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word

open Filter Stable
open Removal (mark mark_map)
open scoped Topology

variable {I J : Type} {F : Data I}

theorem loss_pull (F : Data I) (u : J → I) (p n a b : List J) :
    loss (fun p n => F (p.map u) (n.map u)) p n a b =
      loss F (p.map u) (n.map u) (a.map u) (b.map u) := by
  simp only [loss, mark_map, List.map_cons, List.map_nil, List.map_append]

theorem Bound.pull (u : J → I) {p n a b : List J}
    (h : Bound F (p.map u) (n.map u) (a.map u) (b.map u)) :
    Bound (fun p n => F (p.map u) (n.map u)) p n a b where
  upper := by simpa only [loss_pull, List.map_append] using h.upper
  lower := by simpa only [loss_pull, List.map_append] using h.lower

theorem loss_scale (F : Data I) (r : I → ℝ) (p n a b : List I) :
    loss (scaled F r r) p n a b =
      (p.map r).prod * (n.map r).prod * ((a.map r).prod * (b.map r).prod) * loss F p n a b := by
  simp only [loss, mark, scaled, Complex.re_ofReal_mul, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, List.map_append, List.prod_append]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : (p.map r).prod = r (p.get i) * ((p.eraseIdx i.val).map r).prod :=
    ((List.getElem_cons_eraseIdx_perm i.isLt).map r).prod_eq.symm
  have hb : (b.map r).prod = r (b.get j) * ((b.eraseIdx j.val).map r).prod :=
    ((List.getElem_cons_eraseIdx_perm j.isLt).map r).prod_eq.symm
  rw [hp, hb]
  ac_rfl

variable {p n a b : List I}

/-- The reverse comparison exchanges the two lists of the second
group, so the same site unit is used for the two signs. -/
theorem Bound.scale (h : Bound F p n a b) (r : I → ℝ) (hr : 0 ≤ r) :
    Bound (scaled F r r) p n a b := by
  let c := (p.map r).prod * (n.map r).prod * ((a.map r).prod * (b.map r).prod)
  have hp (l : List I) : 0 ≤ (l.map r).prod := List.prod_nonneg fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hr i
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (hp p) (hp n)) (mul_nonneg (hp a) (hp b))
  have h₁ : (scaled F r r (p ++ a) (n ++ b)).re = c * (F (p ++ a) (n ++ b)).re := by
    simp only [scaled, Complex.re_ofReal_mul, List.map_append, List.prod_append, c]
    ac_rfl
  have h₂ : (scaled F r r p n).re * (scaled F r r a b).re = c * ((F p n).re * (F a b).re) := by
    simp only [scaled, Complex.re_ofReal_mul, c]
    ac_rfl
  have h₃ : loss (scaled F r r) p n b a = c * loss F p n b a := by
    rw [loss_scale, mul_comm (b.map r).prod]
  constructor
  · rw [h₁, h₂, show loss (scaled F r r) p n a b = c * loss F p n a b from
      loss_scale F r p n a b, ← mul_add]
    exact mul_le_mul_of_nonneg_left h.upper hc
  · rw [h₁, h₂, h₃, ← mul_add]
    exact mul_le_mul_of_nonneg_left h.lower hc

variable {α : Type*} {L : Filter α} {A : α → Data I}

theorem tendsto_loss (ht : ∀ p n, Tendsto (fun i => A i p n) L (𝓝 (F p n)))
    (p n a b : List I) : Tendsto (fun i => loss (A i) p n a b) L (𝓝 (loss F p n a b)) := by
  have hr (p n : List I) : Tendsto (fun i => (A i p n).re) L (𝓝 (F p n).re) :=
    (Complex.continuous_re.tendsto _).comp (ht p n)
  exact tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    (hr [p.get i] [b.get j]).mul (hr (p.eraseIdx i.val ++ a) (n ++ b.eraseIdx j.val))

theorem Bound.of_tendsto [L.NeBot] (h : ∀ᶠ i in L, Bound (A i) p n a b)
    (ht : ∀ p n, Tendsto (fun i => A i p n) L (𝓝 (F p n))) : Bound F p n a b := by
  have hr (p n : List I) : Tendsto (fun i => (A i p n).re) L (𝓝 (F p n).re) :=
    (Complex.continuous_re.tendsto _).comp (ht p n)
  have h₁ := hr (p ++ a) (n ++ b)
  have h₂ := (hr p n).mul (hr a b)
  exact ⟨le_of_tendsto_of_tendsto h₁ (h₂.add (tendsto_loss ht p n a b)) (h.mono fun _ e => e.upper),
    le_of_tendsto_of_tendsto h₂ (h₁.add (tendsto_loss ht p n b a)) (h.mono fun _ e => e.lower)⟩

theorem loss_zero (h : ∀ i ∈ p, ∀ j ∈ b, F [i] [j] = 0) : loss F p n a b = 0 := by
  unfold loss mark
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  simp only [h _ (List.get_mem p i) _ (List.get_mem b j), Complex.zero_re, zero_mul]

theorem Bound.eq (h : Bound F p n a b)
    (h₁ : ∀ i ∈ p, ∀ j ∈ b, F [i] [j] = 0) (h₂ : ∀ i ∈ p, ∀ j ∈ a, F [i] [j] = 0) :
    (F (p ++ a) (n ++ b)).re = (F p n).re * (F a b).re := by
  exact le_antisymm (by simpa only [loss_zero h₁, add_zero] using h.upper)
    (by simpa only [loss_zero h₂, add_zero] using h.lower)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word
