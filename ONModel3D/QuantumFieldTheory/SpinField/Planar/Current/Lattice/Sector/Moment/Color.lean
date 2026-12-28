module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Twelfth

/-!
# Twelfth moment of an aggregate of local readings

Sort the translates by their residues. Within one residue class all
cubes are far apart, so the joint comparison applies. The number of
classes depends only on the inner radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Posterior
open Stress.Fixed.Construction.Displacement.Report (wall)
open Stress.Fixed.Gap.Screen.Flow
open QFTInfra.LatticeMaximalCorrelation renaming shift → push
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {r s n : ℕ} {A C U V δ : ℝ} {F : Site → Observable}

/-- The residue of a site modulo a cube which contains the interaction range. -/
def residue (s : ℕ) (x : Site) : Fin 3 → ℤ := fun i => x i % (49 * s : ℕ)

def residues (s : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (0:ℤ) (49 * s : ℕ)

theorem residues_card (s : ℕ) : (residues s).card = (49 * s) ^ 3 := by
  simp [residues, Fintype.card_piFinset]
  omega

theorem residue_mem (hs : 0 < s) (x : Site) : residue s x ∈ residues s := by
  have hp : (0:ℤ) < (49 * s : ℕ) := by exact_mod_cast (by omega : 0 < 49 * s)
  exact Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩

/-- The translates with a common residue. -/
def group (r s : ℕ) (k : Fin 3 → ℤ) : Finset Site :=
  (box (2*r)).filter fun x => residue s x = k

theorem group_separated (hs : 0 < s) {k : Fin 3 → ℤ} {x y : Site}
    (hx : x ∈ group r s k) (hy : y ∈ group r s k) (hxy : x ≠ y) :
    16 * (↑(3*s : ℕ) : ℝ) < dist x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have he : x i % (49 * s : ℕ) = y i % (49 * s : ℕ) :=
    (congrFun (Finset.mem_filter.mp hx).2 i).trans (congrFun (Finset.mem_filter.mp hy).2 i).symm
  have hd : ((49 * s : ℕ) : ℤ) ∣ x i - y i := Int.ModEq.dvd (Int.ModEq.symm he)
  have ha : ((49 * s : ℕ) : ℤ) ≤ |x i - y i| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hi)) ((dvd_abs _ _).mpr hd)
  have hr : ((49 * s : ℕ) : ℝ) ≤ dist (x i) (y i) := by
    rw [Int.dist_eq]
    exact_mod_cast ha
  refine lt_of_lt_of_le ?_ (hr.trans (dist_le_pi_dist x y i))
  exact_mod_cast (by omega : 16 * (3*s) < 49 * s)

theorem group_card (hs : 0 < s) (hr : s ≤ r) (k : Fin 3 → ℤ) :
    ((group r s k).card : ℝ) ≤ (4 * ((r:ℝ)/s)) ^ 3 := by
  let L := 49 * s
  let t := 2*r / L
  have hL : 0 < L := by omega
  have ht : 2*r < L * (t+1) := Nat.lt_mul_div_succ _ hL
  let T : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-((t:ℤ)+1)) t
  have hc : (group r s k).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun x i => x i / (L:ℤ)) (fun x hx => ?_) ?_
    · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
      have hb := (box_mem_iff _ _).mp (Finset.mem_filter.mp hx).1 i
      have ht' : (2*(r:ℤ)) < L * (t+1) := by exact_mod_cast ht
      have hL' : (0:ℤ) < L := by exact_mod_cast hL
      push_cast at hb
      constructor
      · exact Int.le_ediv_of_mul_le hL' (by nlinarith [hb.1])
      · exact Int.lt_add_one_iff.mp (Int.ediv_lt_of_lt_mul hL' (by nlinarith [hb.2]))
    · intro x hx y hy he
      funext i
      have h₁ : x i % (L:ℤ) = y i % (L:ℤ) :=
        (congrFun (Finset.mem_filter.mp hx).2 i).trans (congrFun (Finset.mem_filter.mp hy).2 i).symm
      have h₂ : x i / (L:ℤ) = y i / (L:ℤ) := congrFun he i
      rw [← Int.mul_ediv_add_emod (x i) L, ← Int.mul_ediv_add_emod (y i) L, h₁, h₂]
  have hT : T.card = (2*t+2)^3 := by
    simp only [T, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hq : 1 ≤ (r:ℝ)/s := (one_le_div hs').mpr (by exact_mod_cast hr)
  have hu : (t:ℝ) ≤ (r:ℝ)/s := by
    refine (Nat.cast_div_le (α := ℝ)).trans ?_
    rw [div_le_div_iff₀ (by exact_mod_cast hL) hs']
    push_cast [L]
    nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hr' : ((group r s k).card : ℝ) ≤ (2*(t:ℝ)+2)^3 := by
    have := hc.trans_eq hT
    exact_mod_cast this
  exact hr'.trans (pow_le_pow_left₀ (by positivity) (by linarith) 3)

/-- The bound for one class, increasing in the number N of its cubes. -/
def classBound (C U V δ N : ℝ) : ℝ :=
  N * (C * U) + 12 * N^11 * (N * (N * (C^2 * ((δ*U + (δ⁻¹)^11) * (1+V)))))

theorem classBound_mono (hC : 0 ≤ C) (hU : 0 ≤ U) (hV : 0 ≤ V) (hδ : 0 < δ) {N M : ℝ}
    (hN : 0 ≤ N) (h : N ≤ M) : classBound C U V δ N ≤ classBound C U V δ M := by
  have hM := hN.trans h
  unfold classBound
  gcongr

theorem classBound_nonneg (hC : 0 ≤ C) (hU : 0 ≤ U) (hV : 0 ≤ V) (hδ : 0 < δ) {N : ℝ}
    (hN : 0 ≤ N) : 0 ≤ classBound C U V δ N := by
  unfold classBound
  positivity

private theorem aggregate_split (hs : 0 < s) (F : Site → Observable) (r : ℕ) :
    aggregate r F = ∑ k ∈ residues s, total (fun x : ↥(group r s k) => x.val) (fun x => F x.val) := by
  rw [aggregate, ← Finset.sum_fiberwise_of_maps_to (t := residues s) (g := residue s)
    fun x _ => residue_mem hs x]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [total]
  exact (Finset.sum_coe_sort (group r s k) fun x => push x (F x)).symm

/-- The twelfth moment of the aggregate. -/
theorem aggregate_twelfth (hc : Costs n C A) (hn : n ≤ s) (hr : 2*s ≤ r)
    (hF : ∀ x, Posterior.Local (3*s) (F x))
    (hU : ∀ x, normMoment (3*s) 12 (F x) ≤ U) (hV : ∀ x, normMoment (3*s) 2 (F x) ≤ V)
    (hδ : 0 < δ) :
    normMoment (3*r) 12 (aggregate r F) ≤
      (((49 * s : ℕ) : ℝ)^3)^12 * classBound C U V δ ((4 * ((r:ℝ)/s))^3) := by
  have hs : 0 < s := by have := hc.lower; omega
  have hU₀ := (normMoment_nonneg _ _ _).trans (hU 0)
  have hV₀ := (normMoment_nonneg _ _ _).trans (hV 0)
  let Z := fun k => total (fun x : ↥(group r s k) => x.val) (fun x => F x.val)
  let Q := classBound C U V δ ((4 * ((r:ℝ)/s))^3)
  let m := ((residues s).card : ℝ)
  have hmem (k) (x : ↥(group r s k)) : x.val ∈ box (3*r) :=
    Cut.box_subset (by omega) (Finset.mem_filter.mp x.2).1
  have hZ (k) : Posterior.Local (3*s + 3*r) (Z k) := total_local (hmem k) fun x => hF x.val
  have hb (k) : normMoment (3*r) 12 (Z k) ≤ Q := by
    cases isEmpty_or_nonempty ↥(group r s k) with
    | inl he =>
      have h₀ : Z k = 0 := Fintype.sum_empty _
      rw [h₀, normMoment]
      simp only [Pi.zero_apply, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero]
      exact classBound_nonneg hc.pos.le hU₀ hV₀ hδ (by positivity)
    | inr he =>
      refine (hc.twelfth_le (by omega : n ≤ 3*s) (by omega : 2*(3*s) ≤ 3*r) (hmem k)
        (fun x y hxy => group_separated hs x.2 y.2 fun h => hxy (Subtype.ext h))
        (fun x => hF x.val) (fun x => hU x.val) (fun x => hV x.val) hδ).trans ?_
      refine classBound_mono hc.pos.le hU₀ hV₀ hδ (Nat.cast_nonneg _) ?_
      rw [Fintype.card_coe]
      exact group_card hs (by omega) k
  have hi (k) (_ : k ∈ residues s) :
      Integrable (fun σ => |Z k σ|^12) (freeCube (3*r)).toMeasure := (hZ k).int_pow _ _
  have hp (σ : SpinConfiguration 2) :
      |aggregate r F σ|^12 ≤ m^11 * ∑ k ∈ residues s, |Z k σ|^12 := by
    rw [aggregate_split hs, Finset.sum_apply]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 12).trans
      (pow_sum_le_card_mul_sum_pow (fun k _ => abs_nonneg _) 11)
  have ha : Integrable (fun σ => |aggregate r F σ|^12) (freeCube (3*r)).toMeasure :=
    (Odd.bounded_pow (aggregate_bounded (fun x => (hF x).bounded) r) 12).integrable _
  refine (integral_mono ha ((integrable_finsetSum _ hi).const_mul _) hp).trans ?_
  rw [integral_const_mul, integral_finsetSum _ hi]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ residues s) => hb k
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  have hm : m = ((49 * s : ℕ) : ℝ)^3 := by
    simp only [m, residues_card]
    push_cast
    ring
  change m^11 * (m * Q) = _
  rw [← hm]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment
end
