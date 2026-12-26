module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Selected
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Dilation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Mixed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Far

/-! The uniform estimate holds in the coordinates of the returning
tail. Pulling back both separated lists converts the fixed tolerance
there into a relative tolerance at the physical return scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open NonGaussian.Harmonic.Spatial (unit unit_pos)
open Collision.Ring (factor)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {Δ : ℝ}
    {F : Tail → FieldLaw 2} {q : Cycle}

/-- A return expressed in a common two-point unit. Its value at the
return radius can vary with the selected tail. -/
@[expose] def ReturnsWith (U : Tail) (ν : State) (z : UnitFn) (μ : FieldLaw 2)
    (g : ℝ → ℝ) (L : Filter ℝ) :=
  ∀ (k : ℕ) {x y : Point 2}, x ≠ y → ∀ {ε : ℝ}, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in L, ∀ P N : Fin k → Point 2,
      (List.ofFn P ++ List.ofFn N).Nodup →
      (∀ i, dist (P i) (r • x) < r * δ) → (∀ i, dist (N i) (r • y) < r * δ) →
      |list U ν z (List.ofFn P) (List.ofFn N) - g r ^ k * reading μ k x y| ≤
        g r ^ k * ε

/-- The returning index need only determine the original field law.
The scale factor is used only at indices of the return filter. -/
theorem returns_map_on {U W : Tail} {V : ℕ → Tail} {L : Filter ℕ}
    {r c : ℕ → ℝ} {g : ℝ → ℝ}
    (h : ∀ U, Snapshot ν S z (F U) U) (ht : Tendsto V L (𝓝 W)) (hw : F W = F U)
    (hr : ∀ (k : ℕ) (x y : Point 2), x ≠ y →
      Tendsto (fun n => reading (F (V n)) k x y) L (𝓝 (reading (F U) k x y)))
    (hp : ∀ n, 0 < r n)
    (hc : ∀ᶠ n in L, 0 < c n ∧ (c n)^2 = g (r n))
    (hs : ∀ᶠ n in L, ∀ {P N : List (Point 2)}, (P ++ N).Nodup →
      list U ν z (P.map (r n • ·)) (N.map (r n • ·)) =
        (c n)^(P.length+N.length) * list (V n) ν z P N) :
    ReturnsWith U ν z (F U) g (map r L) := by
  intro k x y hxy ε he
  have hlim := hr k x y hxy
  rw [← hw] at hlim
  obtain ⟨δ,hδ,hb⟩ := mixed_uniform_on h ht k hxy hlim he
  rw [hw] at hb
  refine ⟨δ,hδ, eventually_map.mpr ?_⟩
  filter_upwards [hb,hc,hs] with n hn hcn hsn P N hi hP hN
  let f (a : Point 2) := (r n)⁻¹ • a
  have hd : ((List.ofFn P).map f ++ (List.ofFn N).map f).Nodup := by
    rw [← List.map_append]
    exact hi.map (smul_right_injective _ (inv_ne_zero (hp n).ne'))
  have hi' : Function.Injective (Sum.elim (f ∘ P) (f ∘ N)) := by
    rw [← Cloud.nodup_ofFn_append, ← List.map_ofFn, ← List.map_ofFn]
    exact hd
  have hu := hn _ _ hi' (fun j => Cloud.unscale_near (hp n) (hP j))
    (fun j => Cloud.unscale_near (hp n) (hN j))
  have hpow : (c n)^(k+k) = g (r n)^k := by rw [← two_mul, pow_mul, hcn.2]
  have hl := hsn hd
  simp only [List.map_map, Function.comp_def, f, smul_inv_smul₀ (hp n).ne', List.map_id',
    List.length_map, List.length_ofFn, hpow] at hl
  have hf : 0 < g (r n)^k := (pow_pos hcn.1 (k+k)).trans_eq hpow
  rw [hl, List.map_ofFn, List.map_ofFn, list_ofFn, ← mul_sub, abs_mul,
    abs_of_pos hf, ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left hu.le hf.le

private theorem returns_map {U : Tail} {V : ℕ → Tail} {L : Filter ℕ} {r : ℕ → ℝ}
    (h : ∀ U, Sample ν S z (F U) Δ U) (ht : Tendsto V L (𝓝 U))
    (hr : ∀ (k : ℕ) (x y : Point 2), x ≠ y →
      Tendsto (fun n => reading (F (V n)) k x y) L (𝓝 (reading (F U) k x y)))
    (hp : ∀ n, 0 < r n)
    (hs : ∀ n, ∀ {P N : List (Point 2)}, (P ++ N).Nodup →
      list U ν z (P.map (r n • ·)) (N.map (r n • ·)) =
        (r n ^ (-Δ))^(P.length+N.length) * list (V n) ν z P N) :
    Returns U ν z (F U) Δ (map r L) := by
  refine returns_map_on (U := U) (g := factor Δ) (c := fun n => r n ^ (-Δ))
    (fun V => (h V).snapshot) ht rfl hr hp ?_ (Eventually.of_forall hs)
  refine Eventually.of_forall fun n => ⟨Real.rpow_pos_of_pos (hp n) _, ?_⟩
  rw [← Real.rpow_mul_natCast (hp n).le, Nat.cast_two, factor,
    show -Δ * 2 = -2 * Δ by ring]

theorem returns_down (h : ∀ U, Sample ν S z (F U) Δ U)
    (ht : Tendsto q.down (q.inward.val : Filter ℕ) (𝓝 q.main))
    (hr : ∀ (k : ℕ) (x y : Point 2), x ≠ y →
      Tendsto (fun n => reading (F (q.down n)) k x y) (q.inward.val : Filter ℕ)
        (𝓝 (reading (F q.main) k x y))) :
    Returns q.main ν z (F q.main) Δ (q.radial : Filter ℝ) := by
  rw [Cycle.radial, Ultrafilter.coe_map]
  exact returns_map h ht hr unit_pos fun n _ _ hi => list_scale_down (h q.main) n hi

theorem returns_up (h : ∀ U, Sample ν S z (F U) Δ U)
    (ht : Tendsto q.up (q.outward.val : Filter ℕ) (𝓝 q.main))
    (hr : ∀ (k : ℕ) (x y : Point 2), x ≠ y →
      Tendsto (fun n => reading (F (q.up n)) k x y) (q.outward.val : Filter ℕ)
        (𝓝 (reading (F q.main) k x y))) :
    Returns q.main ν z (F q.main) Δ q.far :=
  returns_map (r := fun n => (2:ℝ)^n) h ht hr (pow_pos zero_lt_two)
    fun n _ _ hi => list_scale_up (h q.main) n hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
