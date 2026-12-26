module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Kernel.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Factor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Symmetry

/-! The highest-charge two-cluster estimate at a distant negative
center. The positive cluster stays in an arbitrary bounded region.
Only the actual point readings are separated. Their target lists
may have arbitrary repetitions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Critical Filter QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ ε R : ℝ} {b : ℕ → ℝ} {e : Point 2} {k : ℕ}

private theorem unscale (h : Input ν S z μ Δ) (hR : 0 < R)
    {P N : List (Point 2)} (hi : (P ++ N).Nodup) (hp : P.length = k) (hn : N.length = k) :
    Spot.list ν z P N = Ring.factor Δ R ^ k *
      Spot.list ν z (P.map fun a => R⁻¹ • a) (N.map fun a => R⁻¹ • a) := by
  have hmap : (P.map (fun a => R⁻¹ • a) ++ N.map (fun a => R⁻¹ • a)).Nodup := by
    rw [← List.map_append]
    exact hi.map (smul_right_injective _ (inv_ne_zero hR.ne'))
  have hpow : (R ^ (-Δ)) ^ (k+k) = Ring.factor Δ R ^ k := by
    rw [← two_mul,pow_mul,← Real.rpow_mul_natCast hR.le,Nat.cast_two,
      Ring.factor,show -Δ * 2 = -2 * Δ by ring]
  simpa only [List.map_map,Function.comp_def,smul_inv_smul₀ hR.ne',List.map_id',
    List.length_map,hp,hn,hpow] using Spot.list_scale h ⟨R,hR⟩ hmap

private theorem unscale_near (hR : 0 < R) {δ : ℝ} {a c : Point 2}
    (h : dist a (R • c) < R * δ) : dist (R⁻¹ • a) c < δ := by
  have he := dist_smul₀ R⁻¹ a (R • c)
  rw [inv_smul_smul₀ hR.ne',Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)] at he
  exact he.trans_lt ((inv_mul_lt_iff₀ hR).mpr h)

/-- A single threshold in R works for every separated pair of actual
configurations in the two bounded clusters. -/
theorem far_readings (h : Input ν S z μ Δ) (hb : CollisionLaw μ Δ b)
    (k : ℕ) (he : e ≠ 0) (x : Point 2) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ u v : Fin k → Point 2, (List.ofFn u ++ List.ofFn v).Nodup →
      (∀ i, ‖u i‖ ≤ B) → (∀ i, dist (v i) (x + R • e) ≤ B) →
      |Spot.list ν z (List.ofFn u) (List.ofFn v) -
        Ring.factor Δ R ^ k * (b k * powerKernel Δ 0 e ^ k)| ≤ Ring.factor Δ R ^ k * ε := by
  obtain ⟨δ,hδ,hc⟩ := Spot.collision_uniform h hb k he.symm hε
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_gt_atTop ((B + ‖x‖) / δ)]
    with R hR hB u v hi hu hv
  have hsmall := (div_lt_iff₀ hδ).mp hB
  let f (a : Point 2) := R⁻¹ • a
  have hu' (i : Fin k) : dist (f (u i)) 0 < δ := by
    apply unscale_near hR
    rw [smul_zero,dist_zero_right]
    exact (hu i).trans_lt ((le_add_of_nonneg_right (norm_nonneg x)).trans_lt hsmall)
  have hv' (i : Fin k) : dist (f (v i)) e < δ := by
    apply unscale_near hR
    refine (dist_triangle _ (x + R • e) _).trans_lt ?_
    rw [dist_add_self_left]
    exact (add_le_add (hv i) le_rfl).trans_lt hsmall
  have hi' : Function.Injective (Sum.elim (f ∘ u) (f ∘ v)) := by
    rw [← nodup_ofFn_append,← List.map_ofFn,← List.map_ofFn,← List.map_append]
    exact hi.map (smul_right_injective _ (inv_ne_zero hR.ne'))
  rw [unscale h hR hi List.length_ofFn List.length_ofFn,List.map_ofFn,List.map_ofFn,
    Spot.list_ofFn,← mul_sub,abs_mul,abs_of_pos (pow_pos (Ring.factor_pos Δ hR) k),← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (hc _ _ hi' hu' hv').le (pow_nonneg (Ring.factor_pos Δ hR).le _)

private theorem Close.enumerate {P X : List (Point 2)} (h : Close 1 P X) (hx : X.length = k) :
    ∃ p : Fin k → Point 2, P = List.ofFn p ∧ ∀ i, ∃ a ∈ X, dist (p i) a < 1 := by
  subst k
  obtain ⟨p,hp,hc⟩ := h.ofFn
  exact ⟨p,hp,fun i => ⟨X.get i,X.get_mem i,hc i⟩⟩

/-- We can take a common neighborhood of radius one around each target.
After division by R these neighborhoods shrink along with both clusters. -/
theorem estimate_far (h : Input ν S z μ Δ) (hb : CollisionLaw μ Δ b)
    (k : ℕ) (he : e ≠ 0) (x : Point 2) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ X Y : List (Point 2), X.length = k → Y.length = k →
      (∀ a ∈ X, ‖a‖ ≤ B) → (∀ a ∈ Y, dist a (x + R • e) ≤ B) →
      Estimate ν z X Y (Ring.factor Δ R ^ k * (b k * powerKernel Δ 0 e ^ k))
        (Ring.factor Δ R ^ k * ε) := by
  filter_upwards [far_readings h hb k he x (1+B) hε] with R hR X Y hx hy hX hY
  refine ⟨1,one_pos,?_⟩
  intro P N hi hp hn
  obtain ⟨u,rfl,hu⟩ := hp.enumerate hx
  obtain ⟨v,rfl,hv⟩ := hn.enumerate hy
  refine hR u v hi ?_ ?_
  · intro i
    obtain ⟨a,ha,hd⟩ := hu i
    rw [← dist_zero_right]
    exact (dist_triangle _ a _).trans (add_le_add hd.le ((dist_zero_right a).trans_le (hX a ha)))
  · intro i
    obtain ⟨a,ha,hd⟩ := hv i
    exact (dist_triangle _ a _).trans (add_le_add hd.le (hY a ha))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
