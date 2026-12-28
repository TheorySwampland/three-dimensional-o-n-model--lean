module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Definition

/-!
# Two angular inputs for a bounded scalar reading

Deleting the upper half changes the marginal at the lower block.
The one-ended bound controls this change, while the two-ended bound
controls the response to the reflected block.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory NonGaussian WallGate
open XY.Current (internalBonds mem_internal internal_mono)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology



namespace Half

variable (D : Half) {r : ℕ} {M y : ℝ} {X : Observable}

theorem covariance_bound (hb : box r ⊆ D.left) (hd : Disjoint (box r) D.upper)
    (hu : Angle.UniformCross D.full (box r) D.upper y)
    (hc : Angle.UniformCross D.full (box r) ((box r).image D.flip) (y^2))
    (hy : 0 ≤ y) (hy' : y ≤ 1/4)
    (hX : Continuous X) (hs : DependsOn X (box r : Set Site))
    (hi : Invariant X) (hm : ∀ σ, |X σ| ≤ M) :
    (∫ σ, X σ * D.turn X σ ∂D.law.toMeasure) - (∫ σ, X σ ∂D.law.toMeasure)^2 ≤
      (20 * y^2 * M)^2 := by
  have hl : DependsOn X (D.left : Set Site) := by
    intro σ τ h
    exact hs fun _ hh => h _ (hb hh)
  let o : ↥D.full := ⟨0, D.left_full (hb (origin_mem _))⟩
  let T := region D.left D.face
  have hf : Continuous (sample D.left X) := continuous_sample hX
  have hZ := total_pos (continuous_siteWeight D.full) (graphWeight_pos _ _ _)
  rw [D.integral_pair o hX hl, D.integral_left o hX hl]
  rw [D.partition] at hZ
  refine (covariance_le T betaChi hf (continuous_siteWeight _) hZ).trans ?_
  rw [← D.partition]
  refine D.centered_bound hb hd hu hc hy hy' hf ?_ (sample_neg hi hl) (sample_inv hi hl)
    (fun _ => hm _)
  exact fun {_ _} h => sample_depends hb hs _ _ h

theorem disjoint_upper (hr : r < D.h) : Disjoint (box r) D.upper := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have h₁ := (coord_le hx 2).2
  have h₂ := (Finset.mem_filter.mp hy).2
  omega

theorem upper_norm {x : Site} (hx : x ∈ D.upper) : (D.h : ℝ) ≤ ‖x‖ := by
  have hz := (Finset.mem_filter.mp hx).2
  refine le_trans ?_ (norm_le_pi_norm x 2)
  rw [Int.norm_eq_abs]
  exact le_trans (by exact_mod_cast hz : (D.h : ℝ) ≤ (x 2 : ℝ)) (le_abs_self _)

theorem flip_far : (D.h : ℝ) ≤ dist (0 : Site) (D.flip 0) := by
  rw [dist_zero_left]
  refine le_trans ?_ (norm_le_pi_norm _ 2)
  rw [D.flip_z, Int.norm_eq_abs, Pi.zero_apply, sub_zero]
  refine le_trans ?_ (le_abs_self _)
  exact_mod_cast (by omega : (D.h : ℤ) ≤ 2*(D.h : ℤ)+1)

theorem flip_move (r : ℕ) : (box r).image D.flip ⊆ move (D.flip 0) (box r) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  have hz : D.flip x - D.flip 0 ∈ box r := by
    rw [Pressure.box_mem_iff]
    intro i
    have hi := coord_le hx i
    rw [Pi.sub_apply, D.flip_apply, D.flip_apply]
    simp only [Pi.zero_apply]
    split
    · subst i
      omega
    · omega
  simpa using (mem_move (D.flip 0) _).mpr hz

theorem finite_bound {σ C K : ℝ} (hp : Thin.PowerOne σ C K) (hq : Thin.PowerCross σ C K)
    (hσ : 0 < σ) (hC : 0 < C)
    (hb : box r ⊆ D.left) (hr : 1 ≤ r) (hs : r < D.h) (hk : K*r ≤ D.h)
    (hy : max C 1 * ((r:ℝ)/D.h)^σ ≤ 1/4)
    (hX : Continuous X) (hf : DependsOn X (box r : Set Site))
    (hi : Invariant X) (hm : ∀ ω, |X ω| ≤ M) :
    (∫ ω, X ω * D.turn X ω ∂D.law.toMeasure) - (∫ ω, X ω ∂D.law.toMeasure)^2 ≤
      (20 * (max C 1 * ((r:ℝ)/D.h)^σ)^2 * M)^2 := by
  have hh : 0 < (D.h : ℝ) := by exact_mod_cast (by omega : 0 < D.h)
  refine D.covariance_bound hb (D.disjoint_upper hs) ?_ ?_ (by positivity) hy hX hf hi hm
  · have hu := hp r D.h hr hk 0 D.full (box r) D.upper
      (fun _ hx => by simpa only [sub_zero] using Critical.mem_box_norm.mp hx)
      (fun _ hx => by simpa only [sub_zero] using D.upper_norm hx)
    exact fun t ht => (hu t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hz : box r ⊆ move 0 (box r) := fun x hx => by simpa using (mem_move 0 x).mpr hx
    have hc := hq r r hr hr 0 (D.flip 0) (by rw [max_self]; exact hk.trans D.flip_far)
      D.full (box r) _ hz (D.flip_move r)
    have hl := Real.rpow_le_rpow (by positivity : 0 ≤ (r:ℝ)/dist 0 (D.flip 0))
      (div_le_div_of_nonneg_left (Nat.cast_nonneg r) hh D.flip_far) hσ.le
    intro t ht
    refine (hc t ht).trans ?_
    rw [mul_assoc, ← sq, mul_pow]
    exact mul_le_mul ((le_max_left C 1).trans (le_self_pow₀ (le_max_right _ _) (by decide)))
      (pow_le_pow_left₀ (by positivity) hl _) (by positivity) (by positivity)

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even
end
