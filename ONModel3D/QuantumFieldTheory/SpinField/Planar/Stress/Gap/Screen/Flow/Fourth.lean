module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Fourth.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Result

/-!
# Uniform fourth moments from the one-bond estimate
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}

namespace FourthMoment


def loss (C : ℝ) := 2*256*4000000^3*C

def remainder (C U q : ℝ) :=
  (2 * 256^2 * 4000000^2 * q^2 + 2 * 256^4 * q^8) * C^2 * U^2

theorem split (n m C U V : ℝ) :
    allowance n m C U V =
      2*n*m^3*C*V + (2*n^2*m^2 + 2*n^4)*C^2*U^2 := by
  rw [allowance]; ring

private theorem small_diagonal {p m C V r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hm : 0 ≤ m) (hc : 0 < C) (hv : 0 < V)
    (hn : p ≤ 256*r^3) (hk : m ≤ 4000000*s^3) (h : 2*loss C*s ≤ r) :
    2*p*m^3*C*(V*s^4) ≤ s^12 * r^4 * (V/2) := by
  calc
    _ ≤ 2*(256*r^3)*(4000000*s^3)^3*C*(V*s^4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hn zero_le_two) (pow_le_pow_left₀ hm hk 3)
        (by positivity) (by positivity)) hc.le) (by positivity)
    _ = s^12 * r^3 * (V/2) * (2 * loss C * s) := by unfold loss; ring
    _ ≤ s^12 * r^3 * (V/2) * r := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem mixed_bound {p m C U r s q : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hn : p ≤ 256*r^3) (hk : m ≤ 4000000*s^3) (h : r ≤ q*s) :
    (2*p^2*m^2 + 2*p^4)*C^2*(U*s^2)^2 ≤ s^12*r^4 * remainder C U q := by
  have hh : 2*p^2*m^2 + 2*p^4 ≤ 2*(256*r^3)^2*(4000000*s^3)^2 + 2*(256*r^3)^4 :=
    add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hn 2) zero_le_two)
      (pow_le_pow_left₀ hm hk 2) (sq_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hn 4) zero_le_two)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sq_nonneg C))
    (sq_nonneg (U*s^2))).trans ?_
  calc
    _ = (2*256^2*4000000^2*s^10*r^4*C^2*U^2)*r^2 +
        (2*256^4*s^4*r^4*C^2*U^2)*r^8 := by ring
    _ ≤ (2*256^2*4000000^2*s^10*r^4*C^2*U^2)*(q*s)^2 +
        (2*256^4*s^4*r^4*C^2*U^2)*(q*s)^8 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 2) (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 8) (by positivity))
    _ = _ := by unfold remainder; ring

theorem upgrade {U V q : ℝ} (hc : Costs n C A) (hs : n ≤ s) (hr : 3*s ≤ r)
    (hU : SquareAt U s) (hV : Valid V s) (hv : 0 < V)
    (h₁ : 2*loss C*s ≤ (r:ℝ)) (h₂ : (r:ℝ) ≤ q*s) (h₃ : 2*remainder C U q ≤ V) :
    Valid V r := by
  have hs' : 0 < s := by have := hc.lower; omega
  have hr' : 0 < r := by omega
  obtain ⟨hp,hm⟩ := cardinal hs' hr'
  have hp' : (0:ℝ) < s := Nat.cast_pos.mpr hs'
  have hq' : (0:ℝ) < r := Nat.cast_pos.mpr hr'
  have hu := small_diagonal hq' hp' (Nat.cast_nonneg _) hc.pos hv hp hm h₁
  have hw := mixed_bound (C := C) (U := U) hq' hp' (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hp hm h₂
  intro i a ha
  have he := recursion hc hs hr hU hV i ha
  rw [split] at he
  have hi := lt_of_lt_of_le (pow_pos hp' 3) (card_ge s)
  refine le_of_mul_le_mul_left (he.trans ((add_le_add hu hw).trans ?_)) (pow_pos hi 4)
  rw [← mul_add]
  calc
    _ ≤ (s:ℝ)^12*(r:ℝ)^4 * V :=
      mul_le_mul_of_nonneg_left (by linarith only [h₃]) (by positivity)
    _ = ((s:ℝ)^3)^4 * (V * (r:ℝ)^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (card_ge s) 4) (by positivity)

end FourthMoment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}

namespace FourthMoment

theorem initial (N : ℕ) : ∃ V : ℝ, 0 < V ∧ ∀ r : ℕ, 0 < r → r ≤ N → Valid V r := by
  choose m hm using fun i : Fin 3 => (atom_local i).bounded.2
  obtain ⟨D,hD⟩ := (Set.finite_range m).bddAbove
  have h (i : Fin 3) (σ : SpinConfiguration 2) : |atom i σ| ≤ D :=
    (hm i σ).trans (hD (Set.mem_range_self i))
  have h₀ : 0 ≤ D := (abs_nonneg _).trans (h 0 (exterior 0))
  let U := ((box N).card:ℝ) * D
  refine ⟨U^4+1, by positivity, ?_⟩
  intro r hr hrN i a ha
  have hu (σ : SpinConfiguration 2) : |array r i a σ| ≤ U := by
    simp only [array, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ box r, D := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (ha x)).trans (h i _)
      _ ≤ U := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card (Cut.box_subset hrN))) h₀
  have hs := Displacement.Report.estimate (3*r) hu
  have hi := ((array_local hr i a).wall (by positivity)).int_pow (3*r) 4
  have hh := integral_mono hi (integrable_const (U^4)) (fun σ =>
    pow_le_pow_left₀ (abs_nonneg _) (hs σ) 4)
  rw [integral_const, probReal_univ, one_smul] at hh
  exact hh.trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hr))))


theorem Valid.mono {V V' : ℝ} (h : Valid V r) (hv : V ≤ V') : Valid V' r :=
  fun i a ha => (h i a ha).trans (mul_le_mul_of_nonneg_right hv (by positivity))

theorem all (ht : Current.BoundedTwist) (hp : BoundedPrediction) :
    ∃ V : ℝ, 0 < V ∧ ∀ r : ℕ, 0 < r → Valid V r := by
  obtain ⟨U,hU,hu⟩ := bounded_square ht hp
  obtain ⟨n,C,A,hc⟩ := costs ht
  obtain ⟨M,hM⟩ := exists_nat_gt (max 64 (2 * loss C))
  have hm₀ : 64 ≤ M := by exact_mod_cast (le_max_left _ _).trans hM.le
  have hm : 2 * loss C ≤ M := (le_max_right _ _).trans hM.le
  obtain ⟨T,hT,hinit⟩ := initial (M*n)
  let V := max T (2 * remainder C U (2*M))
  have hV : 0 < V := hT.trans_le (le_max_left _ _)
  have hv : 2 * remainder C U (2*M) ≤ V := le_max_right _ _
  refine ⟨V,hV,?_⟩
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rcases le_total r (M*n) with h | h
    · exact (hinit _ hr h).mono (le_max_left _ _)
    obtain ⟨hs,hh,hw,hl,hq⟩ := scales hc.lower hm₀ h
    have h₀ : 0 < r/M := by have := hc.lower; omega
    have hi : 2*loss C*(↑(r/M:ℕ):ℝ) ≤ r :=
      (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (r/M))).trans (by exact_mod_cast hh)
    exact upgrade hc hs hw (hu _ h₀) (ih _ hl h₀) hV hi hq hv

theorem current {V : ℝ} (hv : Valid V (2*r)) (hr : 0 < r) (i : Fin 3) :
    normMoment (6*r) 4 (wall (6*r) (J r i)) ≤ 12^4*V := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [J_array hr, wall_coeff, normMoment_smul, abs_of_nonneg (by positivity : 0 ≤ 6/(r:ℝ)),
    show 6*r = 3*(2*r) by omega]
  refine (mul_le_mul_of_nonneg_left (hv i _ (scaled_le hr i))
    (by positivity : 0 ≤ (6/(r:ℝ))^4)).trans_eq ?_
  push_cast
  field_simp
  ring

end FourthMoment

open Construction.WallGate

def Fourth (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ i : Fin 3,
    (∫ σ, |gibbsAverage (box (6*r-1)) (J r i) σ|^4 ∂ν.toMeasure) ≤ D ∧
    ∀ k : ℕ, 6*r ≤ k →
      (∫ σ, |gibbsAverage (box (6*r-1)) (J r i) σ|^4 ∂(freeCube k).toMeasure) ≤ D

theorem BoundedPrediction.fourth (h : BoundedPrediction) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) : Fourth ν := by
  obtain ⟨C,hC,hc⟩ := cost_inner ht
  obtain ⟨V,hV,hv⟩ := FourthMoment.all ht h
  refine ⟨C*(12^4*V), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with r hr i
  have hx : IsBoundedObservable (J r i) := .of_continuous (J_continuous _ _)
  have hs := (J_dependsOn r i).mono (Finset.coe_subset.mpr
    (Cut.box_subset (by omega : 2*r ≤ 6*r)))
  have hl := wall_dependsOn (by positivity) hx.1 hs
  let Y := wall (6*r) (J r i)
  have hy : IsBoundedObservable (magnitude 2 Y) := Odd.bounded_pow (hx.gibbsAverage _) 2
  have hs' : DependsOn (magnitude 2 Y) (cubeWall (6*r) : Set Site) :=
    fun _ _ e => congrArg (fun t : ℝ => |t|^2) (hl e)
  have hcost := hc (6*r) (by omega)
  have hm : normMoment (6*r) 2 (magnitude 2 Y) ≤ 12^4*V := by
    simpa only [normMoment, magnitude, abs_pow, abs_abs, ← pow_mul, show 2*2 = 4 by rfl] using!
      FourthMoment.current (hv _ (by positivity)) hr i
  have hh := mul_le_mul_of_nonneg_left hm hC.le
  constructor
  · simpa only [magnitude, ← pow_mul, show 2*2 = 4 by rfl] using!
      (wall_square hν hC (by positivity) hcost hy hs').trans hh
  intro k hk
  simpa only [magnitude, ← pow_mul, show 2*2 = 4 by rfl] using!
    (volume_square hC (by positivity) hk hcost hy hs').trans hh

theorem BoundedMirror.bounds (h : BoundedMirror ν) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) : Bounds ν := by
  obtain ⟨A,hA,ha⟩ := (h.predictions hν ht).fourth hν ht
  obtain ⟨B,hB,hb,_⟩ := h.clipped hν ht
  refine ⟨A+B, by positivity, ?_⟩
  filter_upwards [ha,hb] with r hr hs i
  exact ⟨(hr i).1.trans (le_add_of_nonneg_right hB.le),
    (hs i).trans (le_add_of_nonneg_left hA.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
