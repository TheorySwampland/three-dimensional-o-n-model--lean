module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Bound

/-! The joint cumulant with two spaced fixed bonds. The free pair of the
low order bound is taken at the fixed bonds, so no short distance is left
unpaid and one spanning tree of all labels remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open MeasureTheory Finset
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Dose.Forest hiding kernel
open Dose.Cumulant hiding Tree
open Exterior.Forest (Envelope Pinned)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ} {M R K n : ℕ}
    {a E d b : ℝ}

private theorem tree_envelope {I : Type} [Fintype I] [DecidableEq I] {x : I → LatticeBond}
    {t : Dose.Cumulant.Tree I} (ht : t.Fits univ) (hR : 0 < R) (hI : Fintype.card I ≤ K)
    (ha : 0 ≤ a) (hE : 0 ≤ E) (hb : |b| ≤ E^Fintype.card I * t.product R a x univ) :
    Envelope R K a E x b := by
  have hne : (univ : Finset I).Nonempty := ⟨t.root,mem_univ _⟩
  have hn : (univ : Finset I) ≠ ⊥ := hne.ne_empty
  let π : Partition I := Finpartition.indiscrete hn
  let g : Finset I → Dose.Cumulant.Tree I := fun _ => t
  have hπ : π.parts = {univ} := rfl
  have hc : Covers π g := fun A hA => by
    rw [hπ,mem_singleton] at hA
    exact hA ▸ ht
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  let r : I → ℝ := fun _ => R
  refine ⟨r,fun _ => ⟨hR',fun h => (lt_irrefl _ h).elim⟩,hb.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hE _)
  have hs : seed π g ∈ roots I K := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hI.trans ?_⟩
    have h : (seed π g).card = 1 := by rw [seed,hπ,image_singleton,card_singleton]
    rw [h,mul_one]
  let q : ↥((seed π g)ᶜ) → I := (glue π g).2
  have ho : Ordered (seed π g) q := hc.ordered
  have hp : q ∈ parents (seed π g) :=
     (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨mem_univ _,ho⟩
  have hw := hc.branch (R := R) (a := a) (x := x) (r := r)
  rw [hπ,prod_singleton,branch] at hw
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) hs)
  refine le_trans (le_of_le_of_eq ?_ hw)
    (single_le_sum (f := fun p => Dose.Forest.weight R a (seed π g) p x r)
      (fun _ _ => (Real.exp_pos _).le) hp)
  exact le_mul_of_one_le_right (Real.exp_pos _).le
    (Real.one_le_exp_iff.mpr (mul_nonneg ha (height_nonneg ..)))

theorem joined_pinned (h : Low ν T M R K a E) (hR : 0 < R) (ha : 0 ≤ a) (hE : 0 ≤ E)
    (hd : 0 < d) {z : Fin 2 → LatticeBond} (hz : d * R ≤ gap (z 0) (z 1)) (n : ℕ) :
    Pinned M R K a (E * mark 1 a d) z (joined ν T M R K z univ n) := by
  intro x _
  have hQ : 1 ≤ mark 1 a d := Real.one_le_exp_iff.mpr (mul_nonneg ha (height_nonneg ..))
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hu : (univ : Finset (Fin n)).disjSum (univ : Finset (Fin 2)) = univ :=
    univ_disjSum_univ
  rw [joined,hu,truncate]
  simp only [StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Series.cut]
  split
  swap
  · exact Envelope.zero _ _ _ (mul_nonneg hE (zero_le_one.trans hQ)) _
  next hc =>
  have hne : (univ : Finset (Fin n ⊕ Fin 2)).Nonempty := ⟨Sum.inr 0,mem_univ _⟩
  obtain ⟨t,ht,hb⟩ := h (Sum.elim x z) univ hne hc
  have hb' := hb (Sum.inr 0) (mem_univ _) (Sum.inr 1) (mem_univ _)
  have hm : mark R a (gap (z 0) (z 1)) ≤ mark 1 a d := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ha)
    refine max_le_max le_rfl (Real.log_le_log (div_pos hR' (gap_pos _ _)) ?_)
    rw [Nat.cast_one,div_le_div_iff₀ (gap_pos _ _) hd,one_mul,mul_comm]
    exact hz
  rw [card_univ] at hb' hc
  refine tree_envelope ht hR hc ha (mul_nonneg hE (zero_le_one.trans hQ)) (hb'.trans ?_)
  rw [mul_pow,mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hE _))
    (Real.exp_pos _).le
  exact hm.trans (le_self_pow₀ hQ (by simp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
end
