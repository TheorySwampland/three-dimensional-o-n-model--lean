module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial

/-! Recover the denominator of the normalized dipole response from
the moving two-point limit of the heated field itself. Only the radial
identity is used to pass from a vector to the axial profile. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Interaction (radius)
open NonGaussian.Bridge.Arm (readCharge_inv freeState_dipole)
open QFTInfra.Foundation
open Stress (position)
open Reheat (kernel profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
  {β : ℕ → ℝ} {P : FieldLaw 2} {x : Point 2}

theorem position_cell (a s : Spacing) (u : Point 2) :
    position a (Collision.cell (mesh a s) u) = s.val • rounded (mesh a s) u := by
  funext i
  change a.val * ((Collision.cell (mesh a s) u i : ℤ) : ℝ) =
    s.val * (a.val / s.val * ((Collision.cell (mesh a s) u i : ℤ) : ℝ))
  rw [← mul_assoc, mul_div_cancel₀ _ s.property.ne']

theorem tendsto_position (ha : Vanishing a) (s : Spacing)
    {v : ℕ → Point 2} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => position (a n) (Collision.cell (mesh (a n) s) (v n))) atTop
      (𝓝 (s.val • x)) := by
  have hz : Tendsto (fun n => (mesh (a n) s).val + dist (v n) x) atTop (𝓝 0) := by
    have hm : Tendsto (fun n => (mesh (a n) s).val) atTop (𝓝 0) := mesh_zero ha s
    simpa only [zero_add] using hm.add (tendsto_iff_dist_tendsto_zero.mp hv)
  have ht : Tendsto (fun n => rounded (mesh (a n) s) (v n)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_triangle _ (v n) x).trans
        (add_le_add (rounded_dist (mesh (a n) s) (v n)) le_rfl))
      hz)
  exact (ht.const_smul s.val).congr fun n => (position_cell (a n) s (v n)).symm

theorem external_eq {b : ℝ} (hb : 0 ≤ b) (z : UnitFn) (a s : Spacing) (u : Position) :
    external (XY.freeState b) z a s u = (z a).val ^ 2 * spinTwoPoint (XY.freeState b)
      (Collision.cell (mesh a s) u.1 - Collision.cell (mesh a s) u.2) := by
  rw [external, ← readCharge_inv, word, inv_div, freeState_dipole hb]
  rfl

/-- The moving displacement can be obtained by rounding two legs
independently. Neither endpoint need coincide with a lattice origin. -/
theorem tendsto_external (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (s : Spacing) {u : Position} (hu : u.1 ≠ u.2) {v : ℕ → Position}
    (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n => external (XY.freeState (β n)) (probeUnit ν S p) (a n) s (v n))
      atTop (𝓝 (kernel P (s.val • (u.1 - u.2)))) := by
  have hx := (tendsto_position ha s hv.fst_nhds).sub (tendsto_position ha s hv.snd_nhds)
  rw [← smul_sub] at hx
  let d (n : ℕ) := Collision.cell (mesh (a n) s) (v n).1 -
    Collision.cell (mesh (a n) s) (v n).2
  have hd : Tendsto (fun n => position (a n) (d n)) atTop (𝓝 (s.val • (u.1 - u.2))) := by
    refine hx.congr fun n => ?_
    funext i
    simp only [d, position, Pi.sub_apply, Int.cast_sub, mul_sub]
  refine (Reheat.tendsto_kernel hν hS hp ha hb h
    (smul_ne_zero s.property.ne' (sub_ne_zero.mpr hu)) hd).congr' ?_
  filter_upwards [hb] with n hn
  exact (external_eq hn.1.le _ _ _ _).symm

/-- The full joint limit on mesh indices and nearby four-point shapes. -/
theorem external_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (hr : ∀ x : Point 2, x ≠ 0 → kernel P x = profile P (radius x))
    (s : Spacing) {u : Shape} (hu : u.2.1 ≠ u.2.2) :
    Tendsto (fun j : ℕ × Shape =>
      external (XY.freeState (β j.1)) (probeUnit ν S p) (a j.1) s j.2.2)
      (atTop ×ˢ 𝓝 u) (𝓝 (profile P (s.val * separation u))) := by
  refine tendsto_iff_seq_tendsto.mpr fun w hw => ?_
  let k (n : ℕ) := (w n).1
  have hk : Tendsto k atTop atTop := tendsto_fst.comp hw
  have hv : Tendsto (fun n => (w n).2.2) atTop (𝓝 u.2) := (tendsto_snd.comp hw).snd_nhds
  have hl : HasFieldLimit atTop (fun i => law (XY.freeState (β (k i))) S
      (probeUnit ν S p) (a (k i))) P := by
    refine ⟨h.1.comp hk, fun n f => ?_⟩
    obtain ⟨hi,hj,ht⟩ := h.2 n f
    exact ⟨hi,fun i => hj (k i),ht.comp hk⟩
  have he : radius (s.val • (u.2.1 - u.2.2)) = s.val * separation u :=
    OrderedPhase.Flat.radius_smul s.property.le _
  rw [← he, ← hr _ (smul_ne_zero s.property.ne' (sub_ne_zero.mpr hu))]
  exact tendsto_external (β := β ∘ k) (a := a ∘ k) hν hS hp
    ((show Tendsto (fun i => (a i).val) atTop (𝓝 0) from ha).comp hk)
    (hk.eventually hb) hl s hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
