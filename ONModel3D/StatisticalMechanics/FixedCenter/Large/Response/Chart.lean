module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Gap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.FieldPartition
import Mathlib.Analysis.Convex.Integral

/-! Comparing the magnetization on an arbitrary quotient with the pressure
of a dyadic torus which embeds in it. Edges across the boundary of the cube
are replaced, and Jensen's inequality is applied inside the cube,
uniform-phase-diagram/center/angle.md, (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total fieldFactor
  fieldFactor_pos)

variable {N : ℕ+} {T : Type} [AddCommGroup T] (p : Site →+ T) (k : ℕ)

/-- The point of the lattice cube with given residues. -/
def corner (x : DyadicTorus k) : Site := fun i => ((x i).val : ℤ)

def chart (x : DyadicTorus k) : T := p (corner k x)

theorem corner_step (x : DyadicTorus k) (i : Fin 3) (hi : (x i).val + 1 < 2^(k+2)) :
    corner k (x + dyadicProjection k (Pi.single i 1)) = corner k x + Pi.single i 1 := by
  funext j
  rw [dyadicProjection_step]
  by_cases hj : j = i
  · subst hj
    have h1 : (1 : ZMod (2^(k+2))).val = 1 := ZMod.val_one'' (by
      have := Nat.one_lt_two_pow (n := k+2) (by omega)
      omega)
    simp only [corner, Pi.add_apply, Pi.single_eq_same]
    rw [ZMod.val_add_of_lt (by rw [h1]; exact hi), h1]
    push_cast
    rfl
  · simp [corner, hj]

theorem chart_step (x : DyadicTorus k) (i : Fin 3) (hi : (x i).val + 1 < 2^(k+2)) :
    chart p k (x + dyadicProjection k (Pi.single i 1)) = chart p k x + p (Pi.single i 1) := by
  rw [chart, corner_step k x i hi, map_add, chart]

/-- The number of residues with one prescribed coordinate. -/
theorem card_face (i : Fin 3) (a : ZMod (2^(k+2))) :
    (Finset.univ.filter fun x : DyadicTorus k => x i = a).card ≤ (2^(k+2))^2 := by
  classical
  have h1 : (Finset.univ.filter fun x : DyadicTorus k => x i = a).card ≤
      (Finset.univ : Finset ({j : Fin 3 // j ≠ i} → ZMod (2^(k+2)))).card := by
    refine Finset.card_le_card_of_injOn (fun x j => x j.val) (fun _ _ => Finset.mem_univ _) ?_
    intro x hx y hy hxy
    funext j
    by_cases hj : j = i
    · subst hj
      rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
    · exact congrFun hxy ⟨j, hj⟩
  refine h1.trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card]
  congr 1
  rw [Fintype.card_subtype_compl]
  simp

variable [Fintype T] [DecidableEq T]

/-- The edges with both endpoints outside the cube. -/
def outer (σ : T → Spin N) : ℝ := ∑ t, ∑ i : Fin 3,
  if t ∉ Set.range (chart p k) ∧ t + p (Pi.single i 1) ∉ Set.range (chart p k) then
    ⟪(σ t).val, (σ (t + p (Pi.single i 1))).val⟫_ℝ else 0

theorem abs_inner_spin_le (s t : Spin N) : |⟪s.val, t.val⟫_ℝ| ≤ 1 := by
  have := abs_real_inner_le_norm s.val t.val
  rwa [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul] at this

variable {p k}

theorem outer_congr {σ τ : T → Spin N} (h : ∀ t, t ∉ Set.range (chart p k) → σ t = τ t) :
    outer p k σ = outer p k τ := by
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hc
  · rw [h _ hc.1, h _ hc.2]
  · rfl

variable (p k)

/-- One direction of the energy comparison. -/
private theorem direction (hi : Function.Injective (chart p k)) (σ : T → Spin N) (i : Fin 3) :
    |(∑ t, ⟪(σ t).val, (σ (t + p (Pi.single i 1))).val⟫_ℝ) -
      ((∑ x : DyadicTorus k, ⟪(σ (chart p k x)).val,
          (σ (chart p k (x + dyadicProjection k (Pi.single i 1)))).val⟫_ℝ) +
        ∑ t, if t ∉ Set.range (chart p k) ∧ t + p (Pi.single i 1) ∉ Set.range (chart p k) then
          ⟪(σ t).val, (σ (t + p (Pi.single i 1))).val⟫_ℝ else 0)| ≤ 3 * ((2:ℝ)^(k+2))^2 := by
  let v := p (Pi.single i 1)
  let f (t : T) : ℝ := ⟪(σ t).val, (σ (t + v)).val⟫_ℝ
  let g (x : DyadicTorus k) : ℝ := ⟪(σ (chart p k x)).val,
    (σ (chart p k (x + dyadicProjection k (Pi.single i 1)))).val⟫_ℝ
  let S : Finset T := Finset.univ.image (chart p k)
  have hS (t : T) : t ∈ S ↔ t ∈ Set.range (chart p k) := by simp [S]
  have hf (t : T) : |f t| ≤ 1 := abs_inner_spin_le _ _
  have hg (x) : |g x| ≤ 1 := abs_inner_spin_le _ _
  let last : Finset (DyadicTorus k) := Finset.univ.filter fun x => x i = -1
  let first : Finset (DyadicTorus k) := Finset.univ.filter fun x => x i = 0
  let enter : Finset T := Finset.univ.filter fun t => t ∉ S ∧ t + v ∈ S
  have hval (x : DyadicTorus k) (hx : x i ≠ -1) : (x i).val + 1 < 2^(k+2) := by
    have h1 := ZMod.val_lt (x i)
    refine lt_of_le_of_ne h1 fun h2 => hx ?_
    have h3 : (((x i).val + 1 : ℕ) : ZMod (2^(k+2))) = 0 := by
      rw [h2]
      exact ZMod.natCast_self _
    push_cast at h3
    rw [ZMod.natCast_zmod_val] at h3
    exact eq_neg_of_add_eq_zero_left h3
  have h1 : ∑ t, f t = ∑ x, f (chart p k x) + ∑ t ∈ Sᶜ, f t := by
    rw [← Finset.sum_add_sum_compl S, Finset.sum_image fun x _ y _ h => hi h]
  have h2 : (∑ t, if t ∉ Set.range (chart p k) ∧ t + v ∉ Set.range (chart p k) then f t else 0) =
      ∑ t ∈ Sᶜ, f t - ∑ t ∈ enter, f t := by
    rw [← Finset.sum_filter, eq_sub_iff_add_eq, ← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, enter,
        Finset.mem_compl, ← hS]
      tauto
    · refine Finset.disjoint_filter.mpr fun t _ ha hb => ?_
      exact ha.2 ((hS _).mp hb.2)
  have h3 : |∑ x, f (chart p k x) - ∑ x, g x| ≤ 2 * ((2:ℝ)^(k+2))^2 := by
    rw [← Finset.sum_sub_distrib]
    have h4 : ∑ x, (f (chart p k x) - g x) = ∑ x ∈ last, (f (chart p k x) - g x) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have hx' : x i ≠ -1 := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [f, g, chart_step p k x i (hval x hx'), v, sub_self]
    rw [h4]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 2 fun x _ => ?_).trans ?_
    · exact (abs_sub _ _).trans (by linarith [hf (chart p k x), hg x])
    · rw [nsmul_eq_mul, mul_comm]
      have := card_face k i (-1)
      have h5 : ((last.card : ℕ) : ℝ) ≤ ((2^(k+2))^2 : ℕ) := Nat.cast_le.mpr this
      push_cast at h5
      linarith
  have h6 : |∑ t ∈ enter, f t| ≤ ((2:ℝ)^(k+2))^2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => hf t).trans ?_
    rw [nsmul_eq_mul, mul_one]
    have hcard : enter.card ≤ first.card := by
      choose! r hr using fun t (ht : t ∈ enter) =>
        (hS (t + v)).mp (Finset.mem_filter.mp ht).2.2
      refine Finset.card_le_card_of_injOn r (fun t ht => ?_) fun t ht u hu htu => ?_
      · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        by_contra h0
        let y : DyadicTorus k := r t - dyadicProjection k (Pi.single i 1)
        have hy : y i ≠ -1 := by
          intro hy
          apply h0
          have : r t i - (1 : ZMod (2^(k+2))) = -1 := by
            simpa [y, dyadicProjection_step] using hy
          linear_combination this
        have hs := chart_step p k y i (hval y hy)
        rw [sub_add_cancel, hr t ht] at hs
        have : t = chart p k y := add_right_cancel hs
        exact (Finset.mem_filter.mp ht).2.1 ((hS t).mpr ⟨y, this.symm⟩)
      · have := hr t ht
        rw [htu, hr u hu] at this
        exact (add_right_cancel this).symm
    have h5 : ((enter.card : ℕ) : ℝ) ≤ ((2^(k+2))^2 : ℕ) :=
      Nat.cast_le.mpr (hcard.trans (card_face k i 0))
    push_cast at h5
    exact h5
  change |∑ t, f t - (∑ x, g x + ∑ t, if t ∉ Set.range (chart p k) ∧
    t + v ∉ Set.range (chart p k) then f t else 0)| ≤ _
  rw [h1, h2]
  have h7 : ∑ x, f (chart p k x) + ∑ t ∈ Sᶜ, f t - (∑ x, g x + (∑ t ∈ Sᶜ, f t -
      ∑ t ∈ enter, f t)) = (∑ x, f (chart p k x) - ∑ x, g x) + ∑ t ∈ enter, f t := by ring
  rw [h7]
  exact (abs_add_le _ _).trans (by linarith)

/-- The number of changed edges is of the order of the surface. -/
theorem energy_chart (hi : Function.Injective (chart p k)) (σ : T → Spin N) :
    |torusEnergy p σ - (torusEnergy (dyadicProjection k) (fun x => σ (chart p k x)) +
      outer p k σ)| ≤ 9 * ((2:ℝ)^(k+2))^2 := by
  have h1 : torusEnergy p σ - (torusEnergy (dyadicProjection k) (fun x => σ (chart p k x)) +
      outer p k σ) = ∑ i : Fin 3, ((∑ t, ⟪(σ t).val, (σ (t + p (Pi.single i 1))).val⟫_ℝ) -
        ((∑ x : DyadicTorus k, ⟪(σ (chart p k x)).val,
          (σ (chart p k (x + dyadicProjection k (Pi.single i 1)))).val⟫_ℝ) +
        ∑ t, if t ∉ Set.range (chart p k) ∧ t + p (Pi.single i 1) ∉ Set.range (chart p k) then
          ⟪(σ t).val, (σ (t + p (Pi.single i 1))).val⟫_ℝ else 0)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, torusEnergy, torusEnergy, outer,
      Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (DyadicTorus k))),
      Finset.sum_comm (s := (Finset.univ : Finset T)) (t := (Finset.univ : Finset (Fin 3)))]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => direction p k hi σ i).trans_eq ?_
  simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
