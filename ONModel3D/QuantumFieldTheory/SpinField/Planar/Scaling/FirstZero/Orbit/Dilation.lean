module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.List.Limit

/-! A dyadic rescaling sends each cell exactly to the cell on the
shifted mesh. Only the field unit changes. Dividing by its ratio
identifies the shifted reading using convergence on the original tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter QFTInfra.Foundation
open Return (Tail shift)
open NonGaussian.Harmonic.Magnetic (mesh)
open NonGaussian.Harmonic.Spatial (unit unit_pos index)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {U V : Tail} {k l : ℕ} {x : Fin k → Point 2} {y : Fin l → Point 2}

private theorem index_scale (r : Spacing) {i j : ℕ}
    (he : Dilation.mesh r (mesh j) = mesh i) (p : Point 2) :
    index i (r.val • p) = index j p := by
  have hu : unit i = r.val * unit j := congrArg Subtype.val he.symm
  funext a
  rw [index, index, translationSite, translationSite, Pi.smul_apply, smul_eq_mul, hu,
    mul_div_mul_left _ _ r.property.ne']

private theorem canonical_scale (ν : State) (z : UnitFn) (r : Spacing) {i j : ℕ}
    (he : Dilation.mesh r (mesh j) = mesh i) (x : Fin k → Point 2) (y : Fin l → Point 2) :
    Spot.canonical ν z ((r.val • ·) ∘ x) ((r.val • ·) ∘ y) i =
      ((z (mesh i)).val / (z (mesh j)).val)^(k+l) * Spot.canonical ν z x y j := by
  have hi : index i ∘ Sum.elim ((r.val • ·) ∘ x) ((r.val • ·) ∘ y) =
      index j ∘ Sum.elim x y := by
    funext a
    cases a with
    | inl t => exact index_scale r he (x t)
    | inr t => exact index_scale r he (y t)
  simp only [Spot.canonical, hi, Spot.read, Spot.value, Fintype.card_sum, Fintype.card_fin]
  rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (z (mesh j)).property.ne')]

private theorem kernel_scale (h : Snapshot ν S z μ U) (r : Spacing) {v : ℕ → ℕ}
    (hm : V.val = U.val.map v)
    (he : ∀ᶠ n in (U.val : Filter ℕ), Dilation.mesh r (mesh (v n)) = mesh n)
    {c : ℝ} (hc : 0 < c)
    (hr : Tendsto (fun n => (z (mesh n)).val / (z (mesh (v n))).val) (U.val : Filter ℕ) (𝓝 c))
    (hi : Function.Injective (Sum.elim x y)) :
    kernel U ν z ((r.val • ·) ∘ x) ((r.val • ·) ∘ y) =
      c^(k+l) * kernel V ν z x y := by
  have hi' : Function.Injective (Sum.elim ((r.val • ·) ∘ x) ((r.val • ·) ∘ y)) := by
    have ha : Sum.elim ((r.val • ·) ∘ x) ((r.val • ·) ∘ y) = (r.val • ·) ∘ Sum.elim x y := by
      funext a
      cases a <;> rfl
    rw [ha]
    exact (smul_right_injective (Point 2) r.property.ne').comp hi
  have hp := pow_ne_zero (k+l) hc.ne'
  have ht : Tendsto (Spot.canonical ν z x y) (V.val : Filter ℕ)
      (𝓝 (kernel U ν z ((r.val • ·) ∘ x) ((r.val • ·) ∘ y) / c^(k+l))) := by
    rw [hm, Ultrafilter.coe_map, tendsto_map'_iff]
    refine ((tendsto_canonical_on h hi').div (hr.pow (k+l)) hp).congr' ?_
    filter_upwards [he] with n hn
    simp only [Pi.div_apply, canonical_scale ν z r hn x y]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (div_ne_zero
      (z (mesh n)).property.ne' (z (mesh (v n))).property.ne'))
  have hk : kernel V ν z x y =
      kernel U ν z ((r.val • ·) ∘ x) ((r.val • ·) ∘ y) / c^(k+l) :=
    ht.limUnder_eq
  rw [hk, mul_div_cancel₀ _ hp]

variable {P N : List (Point 2)}

private theorem list_scale (h : Snapshot ν S z μ U) (r : Spacing) {v : ℕ → ℕ}
    (hm : V.val = U.val.map v)
    (he : ∀ᶠ n in (U.val : Filter ℕ), Dilation.mesh r (mesh (v n)) = mesh n)
    {c : ℝ} (hc : 0 < c)
    (hr : Tendsto (fun n => (z (mesh n)).val / (z (mesh (v n))).val) (U.val : Filter ℕ) (𝓝 c))
    (hi : (P ++ N).Nodup) :
    list U ν z (P.map (r.val • ·)) (N.map (r.val • ·)) =
      c^(P.length+N.length) * list V ν z P N := by
  have ht := kernel_scale h r hm he hc hr (Spot.injective_iff.mpr hi)
  rw [← list_ofFn, ← List.map_ofFn, ← List.map_ofFn, List.ofFn_get, List.ofFn_get] at ht
  exact ht

private theorem mesh_up (U : Tail) (m : ℕ) :
    ∀ᶠ n in (U.val : Filter ℕ),
      Dilation.mesh ⟨(2:ℝ)^m, pow_pos zero_lt_two m⟩ (mesh (n+m)) = mesh n := by
  refine Eventually.of_forall fun n => Subtype.ext ?_
  change (2:ℝ)^m * unit (n+m) = unit n
  rw [unit, unit, pow_add, mul_inv_rev, mul_inv_cancel_left₀ (by positivity : (2:ℝ)^m ≠ 0)]

private theorem mesh_down (U : Tail) (m : ℕ) :
    ∀ᶠ n in (U.val : Filter ℕ),
      Dilation.mesh ⟨unit m, unit_pos m⟩ (mesh (n-m)) = mesh n := by
  filter_upwards [(eventually_ge_atTop m).filter_mono U.property] with n hn
  apply Subtype.ext
  change unit m * unit (n-m) = unit n
  rw [unit, unit, unit, ← mul_inv, ← pow_add, Nat.add_sub_of_le hn]

theorem list_scale_up_on (h : Snapshot ν S z μ U) (m : ℕ) {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n => (z (mesh n)).val / (z (mesh (n+m))).val) (U.val : Filter ℕ) (𝓝 c))
    (hi : (P ++ N).Nodup) :
    list U ν z (P.map fun x => ((2:ℝ)^m) • x) (N.map fun x => ((2:ℝ)^m) • x) =
      c^(P.length+N.length) * list (shift^[m] U) ν z P N :=
  list_scale h ⟨(2:ℝ)^m, pow_pos zero_lt_two m⟩ (Return.shift_up m U) (mesh_up U m) hc ht hi

theorem list_scale_down_on (h : Snapshot ν S z μ U) (m : ℕ) {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n => (z (mesh n)).val / (z (mesh (n-m))).val) (U.val : Filter ℕ) (𝓝 c))
    (hi : (P ++ N).Nodup) :
    list U ν z (P.map fun x => unit m • x) (N.map fun x => unit m • x) =
      c^(P.length+N.length) * list (shift.symm^[m] U) ν z P N :=
  list_scale h ⟨unit m, unit_pos m⟩ (Return.shift_down m U) (mesh_down U m) hc ht hi

private theorem ratio_tendsto (h : Regular ν z Δ) (r : Spacing) {v : ℕ → ℕ}
    (hm : V.val = U.val.map v)
    (he : ∀ᶠ n in (U.val : Filter ℕ), Dilation.mesh r (mesh (v n)) = mesh n) :
    Tendsto (fun n => (z (mesh n)).val / (z (mesh (v n))).val) (U.val : Filter ℕ)
      (𝓝 (r.val ^ (-Δ))) := by
  have hv : Tendsto v (U.val : Filter ℕ) (V.val : Filter ℕ) := by
    rw [hm, Ultrafilter.coe_map]
    exact le_rfl
  refine ((h.ratio r).comp ((mesh_tendsto V).comp hv)).congr' ?_
  filter_upwards [he] with n hn
  simp only [Function.comp_apply, hn]

theorem list_scale_up (h : Sample ν S z μ Δ U) (m : ℕ) (hi : (P ++ N).Nodup) :
    list U ν z (P.map fun x => ((2:ℝ)^m) • x) (N.map fun x => ((2:ℝ)^m) • x) =
      (((2:ℝ)^m)^(-Δ))^(P.length+N.length) * list (shift^[m] U) ν z P N :=
  list_scale_up_on h.snapshot m (Real.rpow_pos_of_pos (pow_pos zero_lt_two m) (-Δ))
    (ratio_tendsto h.toRegular ⟨(2:ℝ)^m, pow_pos zero_lt_two m⟩
      (Return.shift_up m U) (mesh_up U m)) hi

theorem list_scale_down (h : Sample ν S z μ Δ U) (m : ℕ) (hi : (P ++ N).Nodup) :
    list U ν z (P.map fun x => unit m • x) (N.map fun x => unit m • x) =
      (unit m ^ (-Δ))^(P.length+N.length) * list (shift.symm^[m] U) ν z P N :=
  list_scale_down_on h.snapshot m (Real.rpow_pos_of_pos (unit_pos m) (-Δ))
    (ratio_tendsto h.toRegular ⟨unit m, unit_pos m⟩ (Return.shift_down m U) (mesh_down U m)) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
