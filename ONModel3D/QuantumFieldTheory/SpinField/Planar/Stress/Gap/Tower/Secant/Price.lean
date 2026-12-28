module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Secant.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Select

/-! # Prediction at the first wall and the secant approximation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

namespace Secant

open Construction.Displacement (step step_mem InBox inBox_bounded rate rate_pos)
open QFTInfra.LatticeMaximalCorrelation (shift incr shift_zero shift_shift)

variable {r k : ℕ} {B R v : ℝ}

open StatisticalMechanics (move)

variable {A C : ℝ}

theorem shift_cost {w : Site} (hw : w ∈ box r) (hr : 2 ≤ r) (hC : 0 < C)
    (hc : WallGate.Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site)) :
    prediction (shift w X) (8*r) ≤ C * prediction X r := by
  have ha : Compact.ApartAt (fun _ : Fin 1 => w) (fun _ => r) :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  have he (_i : Fin 1) : move w (box (4*r)) ⊆ box (8*r-1) := by
    intro v hv
    obtain ⟨x, hx', rfl⟩ := Finset.mem_map.mp hv
    exact Critical.Cut.box_subset (by omega : r + 4*r ≤ 8*r-1) (Displacement.add_mem hw hx')
  have h := Infinity.product_price (X := fun _ => X) ha (fun _ => by omega)
    (by omega : 0 < 8*r) he hC (fun _ => hc) (fun _ => hX) (fun _ => hx)
  have heq : boxWord (fun _ : Fin 1 => w) (fun _ => X) = shift w X := by
    funext σ
    rw [boxWord, Fin.prod_univ_one]
    rfl
  rw [heq, Fin.prod_univ_one, pow_one] at h
  exact h

theorem diff_cost (hr : 2 ≤ r) (hC : 0 < C)
    (hc : WallGate.Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site))
    (a₀ : Spacing) (i : Fin 3)
    (hb : prediction X r ≤ A * (a₀.val * r) ^ (-p)) :
    prediction (diff a₀ i r X) (8*r) ≤
      (2 * C * A * (8:ℝ) ^ (p+1)) * (a₀.val * ((8*r : ℕ) : ℝ)) ^ (-(p+1)) := by
  have ha := mul_pos a₀.property (Nat.cast_pos.mpr (by omega : 0 < r))
  have h₁ := shift_cost (step_box i r) hr hC hc hX hx
  have h₂ := shift_cost (Displacement.origin_mem r) hr hC hc hX hx
  rw [shift_zero] at h₂
  have ht := prediction_add_le (X := shift (r • step i) X) (hX.translate (r • step i)) (hX.smul (-1)) (8*r)
  rw [prediction_smul, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at ht
  rw [diff, prediction_smul, abs_of_pos (inv_pos.mpr ha)]
  refine (mul_le_mul_of_nonneg_left (ht.trans ((add_le_add h₁ h₂).trans
    (add_le_add (mul_le_mul_of_nonneg_left hb hC.le) (mul_le_mul_of_nonneg_left hb hC.le))))
    (inv_nonneg.mpr ha.le)).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm a₀.val (8:ℝ),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) ha.le,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8), neg_add, Real.rpow_add ha, Real.rpow_neg_one]
  have := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 8) (p+1)
  field_simp
  ring

def family (V : PointSource n) (i : Fin 3) (t : ℝ) (j : ℕ) : Observable :=
  diff (mesh (n j)) i ⌊t * n j⌋₊ (V.X j)

def outer (n : ℕ → ℕ) (t : ℝ) (j : ℕ) : ℕ := 8 * ⌊t * n j⌋₊

theorem outer_large (hn : Tendsto n atTop atTop) (hu : 0 < u) :
    Tendsto (outer n u) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by norm_num : 0 < 8))
    (fraction_grows hn hu)

theorem outer_small (n : ℕ → ℕ) (k : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop, k * outer n t j ≤ n j := by
  have h : Tendsto (fun t : ℝ => k * (8*t)) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using (h₀.const_mul 8).const_mul (k:ℝ)
  filter_upwards [h.eventually_le_const zero_lt_one, self_mem_nhdsWithin] with t ht ht'
  refine .of_forall fun j => ?_
  rw [outer, ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hv : 0 < t := ht'
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Nat.floor_le (by positivity : 0 ≤ t * n j)) (by norm_num : (0:ℝ) ≤ 8))
    (Nat.cast_nonneg k)).trans ?_
  rw [← mul_assoc (8:ℝ), ← mul_assoc]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) ht

theorem approximation (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hd : V.Degree p) (hs : V.Singlet) (i : Fin 3) :
    ∃ B R : ℝ, Approximation ν n (p+1) B R (family V i) (outer n) := by
  obtain ⟨C, hC, hc⟩ := WallGate.cost_inner ht
  obtain ⟨B, R, hB, hR, hm⟩ := compact_mirror hν ht hn hd
  obtain ⟨A, hA, ha⟩ := hd
  let D := 2 * C * (A+1) * (8:ℝ)^(p+1)
  let L := max D (3 * rate * B)
  refine ⟨L, R, (show 0 < D from by unfold D; positivity).trans_le (le_max_left ..), hR,
    ?_, ?_, outer_small n⟩
  · filter_upwards [ha, self_mem_nhdsWithin] with t ht₁ ht₂
    have ht' : 0 < t := ht₂
    have hi := PointSource.fraction_limit hn ht'
    have hj := ((hi.rpow_const (p := -p) (Or.inl ht'.ne')).const_mul (A+1)).eventually_const_le
      (mul_lt_mul_of_pos_right (lt_add_one A) (Real.rpow_pos_of_pos ht' (-p)))
    have hg := fraction_grows hn ht'
    filter_upwards [ht₁, hj, V.support_fraction ht', hg.eventually_ge_atTop 2,
      hm t ht', (hi.const_mul 16).eventually_const_le (by linarith : t < 16*t)]
      with j hx hx' hsup hr hmirror hlow
    have hy := dependsOn_box_mono hsup (V.support j)
    refine ⟨scalar (hs j) _ _ _, support hy _ i, ?_, ?_⟩
    · exact (diff_cost hr hC (hc _ hr) (V.bounded j) hy _ i (hx.trans hx')).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg
          (mul_nonneg (mesh _).property.le (Nat.cast_nonneg _)) _))
    · intro k hk hk'
      have he : 16 * ⌊t * n j⌋₊ ≤ k := by unfold outer at hk; omega
      have hl : t ≤ (mesh (n j)).val * k := by
        have he' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr he)
          (mesh (n j)).property.le
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm] at he'
        exact hlow.trans he'
      exact (mirror_power hν (inBox_bounded ν (V.bounded j) hy) (by omega) he _ i
        (hmirror k ⟨hl, hk'⟩)).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
          (Real.rpow_nonneg (mul_nonneg (mesh _).property.le (Nat.cast_nonneg _)) _))
  · filter_upwards [self_mem_nhdsWithin] with t ht'
    exact outer_large hn ht'

end Secant

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
