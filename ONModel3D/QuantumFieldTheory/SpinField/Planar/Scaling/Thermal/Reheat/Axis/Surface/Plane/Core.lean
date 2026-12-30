module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Sector.FromHeat
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Warm

/-! The regular part of the whole-plane embedding is closed under
the physical clock. To test preservation under a local reading it
suffices to advance the reading by one microscopic transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra Recover Complex
open Light.Plane (readings count speed speed_pos speed_limit tick_succ_limit pad_succ_limit)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U)

/-- The part of the embedded whole plane in the regular space of the clock. -/
def core (t : ℕ → ℝ) : Submodule ℂ ((clock b t).regular V) :=
  (LinearMap.range (embed b hv).toLinearMap).comap ((clock b t).regular V).subtype

theorem core_closed (t : ℕ → ℝ) : IsClosed (core b hv t : Set ((clock b t).regular V)) := by
  change IsClosed (Subtype.val ⁻¹' Set.range (embed b hv))
  exact (embed b hv).isometry.isClosedEmbedding.isClosed_range.preimage continuous_subtypeVal

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

theorem core_ground : ground b hv ht ∈ core b hv t := by
  exact ⟨vector U (vacuum b), embed_vacuum b hv⟩

include ht in
theorem core_time {z : ℂ} (hz : 0 ≤ z.im) {x : (clock b t).regular V}
    (hx : x ∈ core b hv t) : (clock b t).dynamics V z x ∈ core b hv t := by
  refine Sector.dynamics_mem_of_heat (clock b t) V (digits_atTop hv) (core b hv t)
    (core_closed b hv t) ?_ hz hx
  intro s hs y hy
  obtain ⟨v, hvy⟩ := (show y.val ∈ LinearMap.range (embed b hv).toLinearMap from hy)
  have hsi : 0 ≤ ((s : ℂ) * I).im := by simpa using hs.le
  change ((clock b t).dynamics V ((s : ℂ) * I) y).val ∈ LinearMap.range (embed b hv).toLinearMap
  change embed b hv v = y.val at hvy
  rw [(clock b t).dynamics_apply V hsi, ← hvy, clock_embed b hv ht hs]
  exact LinearMap.mem_range_self _ _

/-- If all supported readings preserve the embedded whole plane, their adjoints
also do, and the physical sector is contained in it. -/
theorem physical_le_core
    (hX : ∀ X ∈ readings V t, ∀ x ∈ core b hv t, (clock b t).compress V X x ∈ core b hv t) :
    physical b hv ht ≤ core b hv t := by
  refine Sector.minimal _ _ _ _ (core_closed b hv t) (core_ground b hv ht)
    (fun u _ hx => core_time b hv ht (z := (u : ℂ)) (by simp) hx) hX ?_
  intro X hread x hx
  obtain ⟨P, hP, hP'⟩ := hread
  rw [← (clock b t).compress_adjoint V X (dagger X) (.of_forall fun _ => rfl)]
  exact hX (dagger X) ⟨P, hP, on_adjoint hP'⟩ x hx

/-- It suffices to test the ambient reading after strictly positive heat times. -/
theorem core_compress_of_heat (X : operators Wave.Layer) (x : (clock b t).regular V)
    (hheat : ∀ s : ℝ, 0 < s →
      (clock b t).evolution V ((s : ℂ) * I) (operator V X x.val) ∈
        LinearMap.range (embed b hv).toLinearMap) :
    (clock b t).compress V X x ∈ core b hv t := by
  let D := clock b t
  let y := D.compress V X x
  have hm (s : ℝ) (hs : 0 < s) : D.dynamics V ((s : ℂ) * I) y ∈ core b hv t := by
    have hsi : 0 < ((s : ℂ) * I).im := by simpa using hs
    change (D.dynamics V ((s : ℂ) * I) y).val ∈ LinearMap.range (embed b hv).toLinearMap
    rw [D.dynamics_apply V hsi.le]
    change D.evolution V ((s : ℂ) * I)
      ((D.regular V).starProjection (operator V X x.val)) ∈ LinearMap.range (embed b hv).toLinearMap
    rw [D.evolution_project V hsi]
    exact hheat s hs
  have hline : Tendsto (fun s : ℝ => (s : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun s : ℝ => (s : ℂ) * I) 0 := by fun_prop
      simpa only [ofReal_zero, zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using (show (0 : ℝ) < s from hs).le
  have hlim : Tendsto (fun s : ℝ => D.dynamics V ((s : ℂ) * I) y) (𝓝[>] 0) (𝓝 y) := by
    have hc := (D.dynamics_continuous V y 0 (by simp)).tendsto.comp hline
    change Tendsto ((fun z : ℂ => D.dynamics V z y) ∘ fun s : ℝ => (s : ℂ) * I) (𝓝[>] 0) (𝓝 y)
    simpa only [Flow.dynamics_zero, one_apply_eq_self] using hc
  refine (core_closed b hv t).mem_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using hm s hs

theorem physical_le_core_of_heat
    (hX : ∀ X ∈ readings V t, ∀ x ∈ core b hv t, ∀ s : ℝ, 0 < s →
      (clock b t).evolution V ((s : ℂ) * I) (operator V X x.val) ∈
        LinearMap.range (embed b hv).toLinearMap) :
    physical b hv ht ≤ core b hv t :=
  physical_le_core b hv ht fun X hread x hx => core_compress_of_heat b hv X x (hX X hread x hx)

def advance : Ultra.operators Wave.Layer := layerPower b (fun _ => 1)

include hv ht in
/-- A single lattice step before a fixed positive heat time has zero effect
on the limiting evolution. -/
theorem clock_advance {s : ℝ} (hs : 0 < s) (x : Ultra.Space V Wave.Layer) :
    (clock b t).evolution V ((s : ℂ) * I) (operator V (advance b) x) =
      (clock b t).evolution V ((s : ℂ) * I) x := by
  let A (p : Index) := transfer (b p.1) p
  let hp (p : Index) : (A p).IsPositive := transfer_positive (b p.1) p
  let hn (p : Index) : ‖A p‖ ≤ 1 := transfer_norm (b p.1) p
  let P := layerPower b (fun i => count t s i + 1)
  have hr := speed_limit hv ht
  have he : (clock b t).evolution V ((s : ℂ) * I) = operator V P :=
    (clock b t).evolution_power V (r := speed t) (e := fun p => Energy.pad (speed t p))
      (speed_pos t) (fun p => Energy.pad_pos (speed_pos t p))
      A hn (Energy.motion_step A hp hn (speed_pos t)) hs
      (m := fun p => Energy.ticks (speed t p) s + 1) ((tick_succ_limit hs).comp hr)
      ((pad_succ_limit hs).comp hr) (X := P) (fun _ => rfl)
  have hmul : operator V P =
      operator V (layerPower b (count t s)) * operator V (advance b) := by
    refine operator_mul V (.of_forall fun p => ?_)
    change A p ^ (count t s p.1 + 1) = A p ^ count t s p.1 * A p ^ 1
    exact pow_add _ _ _
  calc
    _ = operator V P x := by rw [hmul, ← clock_power b hv ht hs]; rfl
    _ = _ := by rw [← he]

/-- Closure under the once-advanced ambient readings suffices to contain the
whole physical vacuum sector in the embedded plane. -/
theorem physical_le_core_of_advance
    (hX : ∀ X ∈ readings V t, ∀ x : Ultra.Space U (family b),
      operator V (advance b) (operator V X (embed b hv x)) ∈
        LinearMap.range (embed b hv).toLinearMap) :
    physical b hv ht ≤ core b hv t := by
  refine physical_le_core_of_heat b hv ht fun X hread x hx s hs => ?_
  obtain ⟨u, hu⟩ := (show x.val ∈ LinearMap.range (embed b hv).toLinearMap from hx)
  change embed b hv u = x.val at hu
  obtain ⟨v, hv'⟩ := hX X hread u
  change embed b hv v = operator V (advance b) (operator V X (embed b hv u)) at hv'
  rw [← hu, ← clock_advance b hv ht hs, ← hv', clock_embed b hv ht hs]
  exact LinearMap.mem_range_self _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
