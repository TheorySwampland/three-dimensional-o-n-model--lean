module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Multiplier.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
import UniqueCFT.Conformal.Notch.Result
import UniqueCFT.Conformal.Pressure.ThinFrame

/-! The two endpoint actions of a plane trace on the physical space.
The initial action belongs to the upper half plane and the final action
to its commutant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open Equator.Loop.Time
open Recovery.Plane (Realization)
open Recovery.Plane.Embedding (j)
open Light.Plane (nested_le rectangle localNet mem_rectangle localNet_mono)
open Rigid.Special.Axis.Trace (actual_grid)
open Rigid.Special.Axis.Transfer (planeComplex)
open UniqueCFT.Geometry.Pulse (above below open_above open_below)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_above_zero)
open UniqueCFT.Modular.Inclusion (Kinematics)
open scoped Topology

/-- A compact support above the edge has a positive gap, also when empty. -/
theorem plane_gap {ψ : Plane → ℝ} (hc : HasCompactSupport ψ) (hs : ∀ p ∈ tsupport ψ, 0 < p 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ tsupport ψ, a ≤ p 1 := by
  rcases (tsupport ψ).eq_empty_or_nonempty with he|hne
  · exact ⟨1,zero_lt_one,fun _ hp => (he ▸ hp : _ ∈ (∅ : Set Plane)).elim⟩
  obtain ⟨p,hp,h⟩ := IsCompact.exists_isMinOn hc hne
    (show Continuous fun p : Plane => p 1 by fun_prop).continuousOn
  exact ⟨_,hs p hp,fun _ hq => h hq⟩

private theorem boxes {ψ : Plane → ℝ} (hc : HasCompactSupport ψ) (hs : ∀ p ∈ tsupport ψ, 0 < p 1) :
    ∃ a b c d : ℂ,
      planeComplex '' tsupport ψ ⊆ rectangle a b ∧ rectangle a b ⊆ above 0 ∧
      planeComplex '' tsupport (ψ ∘ reversePlane) ⊆ rectangle c d ∧ rectangle c d ⊆ below 0 := by
  obtain ⟨δ,hδ,hg⟩ := plane_gap hc hs
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport ψ) from hc).isBounded.exists_norm_le
  have hb (p : Plane) (hp : p ∈ tsupport ψ) (i : Fin 2) : -R ≤ p i ∧ p i ≤ R :=
    abs_le.mp ((PiLp.norm_apply_le p i).trans (hR _ hp))
  refine ⟨⟨-R,δ⟩,⟨R,R⟩,⟨-R,-R⟩,⟨R,-δ⟩,?_,?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact mem_rectangle.mpr ⟨⟨(hb p hp 0).1,hg p hp⟩,(hb p hp 0).2,(hb p hp 1).2⟩
  · exact fun _ hz => hδ.trans_le (mem_rectangle.mp hz).1.2
  · rintro _ ⟨p,hp,rfl⟩
    have h : reversePlane p ∈ tsupport ψ := by
      change p ∈ tsupport (ψ ∘ reversePlane.toHomeomorph) at hp
      rwa [tsupport_comp_eq_preimage] at hp
    have h₀ := hb _ h 0
    have h₁ := (hb _ h 1).2
    have h₂ := hg _ h
    rw [reversePlane_zero] at h₀
    rw [reversePlane_one] at h₁ h₂
    exact mem_rectangle.mpr ⟨⟨h₀.1,neg_le.mp h₁⟩,h₀.2,le_neg.mp h₂⟩
  · exact fun _ hz => (mem_rectangle.mp hz).2.2.trans_lt (neg_lt_zero.mpr hδ)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "htU" => ht.mono_left hu
local notation "P₀" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

/-- A bounded Lipschitz function at the two ends of a half turn. -/
theorem slab_endpoints (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (K : Kinematics P₀)
    {M : MomentFamily 2} {hm : RepresentsMoments Q M} {ψ : Plane → ℝ} {X : Field 2 → ℝ}
    (w : SlabReading hm ψ X) (hs : ∀ q ∈ tsupport ψ, 0 < q 1)
    {f : ℝ → ℝ} {k c : ℝ} (hf : Continuous f) (hk : 0 < k) (hc : 0 < c)
    (hlip : ∀ y x, |f y - f x| ≤ k * |y - x|) (hb : ∀ x, |f x| ≤ c) :
    Multiplier ((P₀).net.cut 0) j₀ c (f ∘ X) ∧
      Multiplier ((P₀).net.cut 0).commutant j₀ c (f ∘ X ∘ tiltField Real.pi) := by
  obtain ⟨a,b,d,e,hψ,hu',hψ',hd'⟩ := boxes w.compact hs
  obtain ⟨X',w',hX'⟩ := w.mirror (tilt_preserving hν hS hp hQ _)
  have hgrid := actual_grid hν hS ha hl hn hu hv ht he
  have hleft : (P₀).net.cut 0 = localNet hν (nested_le U hv) htU (above 0) :=
    (planeNet_above_zero _).symm.trans (hgrid.plane (open_above 0))
  have hright : ((P₀).net.cut 0).commutant = localNet hν (nested_le U hv) htU (below 0) := by
    rw [← planeNet_above_zero,UniqueCFT.Entropy.Notch.half_dual K]
    exact hgrid.plane (open_below 0)
  rw [hright,hleft]
  exact ⟨(slab_multiplier r hν hS ha hl hn hu (nested_le U hv) ht he hp hQ w hψ hf hk hc hlip hb).mono
      (localNet_mono _ _ _ hu') le_rfl,
    ((slab_multiplier r hν hS ha hl hn hu (nested_le U hv) ht he hp hQ w' hψ' hf hk hc hlip hb).mono
      (localNet_mono _ _ _ hd') le_rfl).congr (hX'.fun_comp f)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
