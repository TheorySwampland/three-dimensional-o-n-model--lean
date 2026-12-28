module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Result

/-!
# Mirror pairs next to the bond on the mirror

The averaged bond at the origin is folded and positive. If its own reading
vanishes, all mirror pairs in front of the mirror may be inserted next to it.
Translation along the mirror gives the other positions of the bond.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold (leg M Positive)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open QFTInfra.Field.CorrelationFunction
open Lattice.Bound (Base)
open Functional (Word mirror flip bondAt Magnetic Separated Front)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M' : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K' : Kernel 2} {Δ : ℝ} {a b : ℕ} {η : ℝ}
    {r h : ℕ → ℕ} {A : ℕ → ℝ}

theorem bond_word : Functional.word (fun _ : Fin 1 => (.inr 0 : Base)) (fun _ => 0) =
    bondAt 0 0 := by
  unfold Functional.word
  rw [Fin.univ_val_map]
  rfl

/-- The identity for the bond at the origin. -/
theorem overlap_origin (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ M' W K' Δ) (ht : BoundedTwist)
    (hb : BoundedPrediction) (hm : Moves ν z a b r h) {w : Word} (hw : Magnetic w)
    (hs : Separated w) (hf : Front w) (h₀ : functional ν z a b r h (bondAt 0 0) = 0) :
    functional ν z a b r h (bondAt 0 0 + (w + flip w)) = 0 := by
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono he.large tendsto_id
  obtain ⟨m, i, p, rfl⟩ := Functional.exists_word hw
  have hp (k : Fin m) : 0 < p k 0 := hf _ (Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)
  have hpi : Function.Injective p := (Functional.word_separated _ _).mp hs
  have hne (k : Fin m) : (0 : Point 2) ≠ p k := fun e => (hp k).ne (congrFun e 0)
  have hi : Function.Injective (Fin.append (fun _ : Fin 1 => (0 : Point 2))
      (Fin.append p fun k => mirror (p k))) := by
    refine Fin.append_injective_iff.mpr ⟨Function.injective_of_subsingleton _,
      Fin.append_injective_iff.mpr ⟨hpi, Functional.mirror_injective.comp hpi,
        fun k k' => Functional.front_ne_mirror (hp k) (hp k')⟩, fun _ k => ?_⟩
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Fin.append_left]
      exact hne k
    · rw [Fin.append_right]
      intro e
      have h₁ := congrFun e 0
      rw [Functional.mirror_zero_coord] at h₁
      exact (neg_neg_of_pos (hp k)).ne h₁.symm
  obtain ⟨δ, hδ, hd⟩ := exists_gap (ι := Unit) fun _ => hi
  have hpδ (k : Fin m) : δ ≤ ‖p k‖ := by
    have hh := hd () (Fin.castAdd _ 0) (Fin.natAdd 1 (Fin.castAdd m k))
      (fun hk => by have := congrArg Fin.val hk; simp at this; omega)
    simpa only [Fin.append_left, Fin.append_right, dist_zero_left] using hh
  have hT (j : ℕ) : heads z r (fun _ : Unit => 1) (fun _ : Fin 1 => .inr 0)
      (fun _ _ _ => 0) j = slot z (r j) (.inr 0) := by
    unfold heads
    rw [Fintype.sum_unique, one_smul, bond_head]
  have hB : SecondOrder z r (heads z r (fun _ : Unit => 1) (fun _ : Fin 1 => .inr 0)
      fun _ _ _ => 0) i p := by
    refine ⟨δ / 8, by positivity, fun κ ε K _ hK hε => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (‖p‖ + δ + 2)
    obtain ⟨B, hB⟩ := bond_prediction (κ := κ) hν hS hl ht hb hr i hδ hpδ hK hε hN
    refine ⟨N, B, ?_, ?_⟩
    · have : (2 : ℝ) ≤ N := by linarith [norm_nonneg p]
      exact_mod_cast this
    filter_upwards [hB] with j hj c hc
    rw [hT]
    exact hj c hc
  have hh := heads_vanish he hν ht hm (fun _ : Unit => 1) (fun _ : Fin 1 => .inr 0)
    (q := fun _ _ => 0) (s := fun _ _ _ => 0)
    (fun _ => tendsto_const_nhds.congr fun j => funext fun _ => (position_zero _).symm)
    i hp (fun _ => hi) (.of_forall fun j => by rw [hT]; exact slot_positive z (r j))
    (by rw [Fintype.sum_unique, one_mul, bond_word]; exact h₀) hB
  rw [Fintype.sum_unique, one_mul, full, bond_word] at hh
  exact hh

/-- The identity for every bond on the mirror. -/
theorem overlap_bond (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ M' W K' Δ) (ht : BoundedTwist)
    (hb : BoundedPrediction) (hm : Moves ν z a b r h)
    (hsh : ∀ w x, Separated w → functional ν z a b r h (Functional.shift x w) =
      functional ν z a b r h w)
    (h₀ : functional ν z a b r h (bondAt 0 0) = 0) {p : Point 2} {w : Word} (hp : p 0 = 0)
    (hw : Magnetic w) (hs : Separated w) (hf : Front w) :
    functional ν z a b r h (bondAt 0 p + w + flip w) = 0 := by
  let w' := Functional.shift (-p) w
  have hw' : Magnetic w' := hw.shift _
  have hs' : Separated w' := (Functional.separated_shift _).mpr hs
  have hf' : Front w' := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    change 0 < y.2 0 + -p 0
    rw [hp, neg_zero, add_zero]
    exact hf y hy
  have hsep : Separated (bondAt 0 0 + (w' + flip w')) := by
    refine Functional.separated_add.mpr ⟨Functional.separated_bondAt _ _,
      Functional.separated_double hf' hs', ?_⟩
    intro x hx y hy
    rw [Multiset.mem_singleton.mp hx]
    intro e
    rcases Multiset.mem_add.mp hy with hy | hy
    · exact (hf' y hy).ne (congrFun e 0)
    · obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.mp hy
      have h₁ := congrFun e 0
      change (0 : ℝ) = mirror y'.2 0 at h₁
      rw [Functional.mirror_zero_coord] at h₁
      linarith [hf' y' hy']
  have hz := overlap_origin he hν hS hl ht hb hm hw' hs' hf' h₀
  rw [← hsh _ p hsep] at hz
  have hmp : mirror p = p := Functional.mirror_fixed hp
  have hback : Functional.shift p w' = w := by
    rw [Functional.shift_shift, neg_add_cancel, Functional.shift_zero]
  have hflip : Functional.shift p (flip w') = flip w := by
    have h₁ := Functional.flip_shift p w'
    rw [hback, hmp] at h₁
    exact h₁.symm
  rw [Functional.shift_add_word, Functional.shift_add_word, Functional.shift_bondAt, zero_add,
    hback, hflip, ← add_assoc] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
