module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Label
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Form

/-! Halve a fixed set L of couplings inside a free box. Keep the
original partition function as a common denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY XY.Current Arm
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (beta_pos)

variable {β : ℝ} [IsBoundaryPhase β]

def region (L : Finset LatticeBond) (n : ℕ) : Finset Site := insert 0 (sites L ∪ box n)

theorem eventually_region (L : Finset LatticeBond) (S : Finset Site) :
    ∀ᶠ n in atTop, S ⊆ region L n := by
  filter_upwards [eventually_subset_box S] with n hn
  exact hn.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

variable (L : Finset LatticeBond) (n : ℕ)

def projection := retract (Λ := region L n) (Finset.mem_insert_self _ _)

theorem proj_mem {x : Site} (hx : x ∈ region L n) : (projection L n x).val = x :=
  retract_val _ hx

theorem contained : L ⊆ internalBonds (region L n) := by
  intro e he
  have hl : sites L ⊆ region L n :=
    Finset.subset_union_left.trans (Finset.subset_insert _ _)
  exact mem_internal.mpr ⟨hl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
    hl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩

variable (β) in
abbrev volume := freeGraph (beta_pos (β := β)).le (region L n)

variable (β) in
def coupling (e : ↥(internalBonds (region L n))) : ℝ :=
  if e.val ∈ L then β / 2 else β

theorem half_le (e) : β/2 ≤ coupling β L n e := by
  unfold coupling
  split
  · exact le_rfl
  · exact half_le_self beta_pos.le

theorem coupling_nonneg (e) : 0 ≤ coupling β L n e :=
  (half_pos beta_pos).le.trans (half_le _ _ e)

def localBond (a : ↥L) := relabel (projection L n) (bond L a)

private theorem localBond_eq (a : ↥L) :
    localBond L n a = (volume β L n).charge ⟨a.val,contained L n a.property⟩ := by
  let e : ↥(internalBonds (region L n)) := ⟨a.val,contained L n a.property⟩
  obtain ⟨hx,hy⟩ := mem_internal.mp e.property
  have h₁ : projection L n a.val.1 = (volume β L n).left e := Subtype.ext (proj_mem L n hx)
  have h₂ : projection L n (target a.val) = (volume β L n).right e := Subtype.ext (proj_mem L n hy)
  rw [localBond,bond,map_div,relabel_evaluation,relabel_evaluation,h₁,h₂]
  rfl

theorem local_sector (m : Counts L) :
    monomial (direction (localBond L n)) m = relabel (projection L n) (sector L m) := by
  rw [sector,monomial,monomial,map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_pow,direction,direction]
  split
  · rfl
  · rw [map_inv]; rfl

private theorem weight_eq (x : ↥(region L n) → Circle) :
    angleWeight (volume β L n).charge (volume β L n).coupling 1 x *
      angleWeight (localBond L n) (-half β L) 1 x =
      angleWeight (volume β L n).charge (coupling β L n) 1 x := by
  let g := volume β L n
  let f (e : ↥(internalBonds (region L n))) :=
    (coupling β L n e - g.coupling e) * re (g.charge e x)
  let j : ↥L ↪ ↥(internalBonds (region L n)) :=
    ⟨fun a => ⟨a.val,contained L n a.property⟩,fun _ _ h => Subtype.ext (congrArg (fun e : ↥(internalBonds (region L n)) => e.val) h)⟩
  have he : (∑ a : ↥L, (-half β L) a * re (localBond L n a x)) = ∑ e, f e := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map j)) (f := f) ?_,
      Finset.sum_map]
    · apply Finset.sum_congr rfl
      intro a _
      rw [localBond_eq (β := β)]
      change -(β / 2) * re (g.charge (j a) x) =
        (coupling β L n (j a) - β) * re (g.charge (j a) x)
      rw [coupling,ite_eq_left (show (j a).val ∈ L from a.property)]
      ring
    · intro e _ hn
      have ha : e.val ∉ L := fun h =>
        hn (Finset.mem_map.mpr ⟨⟨e.val,h⟩,Finset.mem_univ _,rfl⟩)
      change (coupling β L n e - β) * _ = _
      rw [coupling,ite_eq_right ha,sub_self,zero_mul]
  simp only [angleWeight,Pi.one_apply,mul_one,← Real.exp_add,he,← Finset.sum_add_distrib]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold f g
  ring

variable (β) in
def partialMoment (p : Charge Site) :=
  coefficient (volume β L n).charge (coupling β L n) (relabel (projection L n) p) /
    partition (volume β L n).charge (volume β L n).coupling 1

theorem partial_series (p : Charge Site) :
    HasSum (fun m => Current.weight (rate (-half β L)) m *
      fourier (volume β L n).charge (volume β L n).coupling
        (relabel (projection L n) (p * sector L m))) (partialMoment β L n p) := by
  let g := volume β L n
  let U := interaction g.charge g.coupling
  let T := ReflectionKernel.functional (product ↥(region L n)) U
    (ContinuousMap.id (↥(region L n) → Circle))
  have ht (a : Charge ↥(region L n)) : T (character a) = coefficient g.charge g.coupling a := by
    change (∫ x, angleWeight g.charge g.coupling 1 x * re (a x) ∂product _) = _
    simp only [coefficient,mul_comm (angleWeight _ _ _ _)]
  have hx (a : Charge ↥(region L n)) : T (character a * interaction (localBond L n) (-half β L)) =
      coefficient g.charge (coupling β L n) a := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change angleWeight (volume β L n).charge (volume β L n).coupling 1 x *
      (re (a x) * angleWeight (localBond L n) (-half β L) 1 x) = _
    rw [mul_left_comm,weight_eq]
  have h := (expansion (localBond L n) (-half β L) (relabel (projection L n) p) T).div_const
    (partition g.charge g.coupling 1)
  simp only [hx,ht,local_sector,← map_mul,mul_div_assoc] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
