module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A functional of bounded degree is a vector of a finite band

The functional is only controlled along small dilations of each fixed
combination of words. The next energy lies strictly above the band, so
every combination orthogonal to the band is sent to zero. The rest is
linear algebra on a finite dimensional space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical QFTInfra.Foundation QFTInfra.CFT Stress Filter
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Multiple.Expansion (orthogonal_decay)
open scoped Topology RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ q C : ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Φ : V →ₗ[ℝ] Space G Δ} {ℓ : V →ₗ[ℝ] ℝ}

/-- Along some widths tending to zero the functional has degree q. -/
def HasDegree (Φ : V →ₗ[ℝ] Space G Δ) (ℓ : V →ₗ[ℝ] ℝ) (q C : ℝ) : Prop :=
  ∀ f : V, ∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℝ in 𝓝[>] 0, |ℓ f| ≤ C * t ^ (-q) * ‖flow G Δ t (Φ f)‖ + ε

theorem small_unit : ∀ᶠ t : ℝ in 𝓝[>] 0, UnitRadius t := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds zero_lt_one)] with t h₀ h₁
  exact ⟨h₀, (show t < 1 from h₁).le⟩

theorem HasDegree.zero (h : HasDegree Φ ℓ q C) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hq : 0 ≤ q) {p : ℝ} (hp : q < p) {f : V}
    (ho : Φ f ∈ (Band G Δ p)ᗮ) : ℓ f = 0 := by
  have hC : Tendsto (fun t : ℝ => |C| * ‖Φ f‖ * t ^ (p - q)) (𝓝[>] 0) (𝓝 0) := by
    have hr := ((Real.continuous_rpow_const (sub_pos.mpr hp).le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Real.zero_rpow (sub_pos.mpr hp).ne'] at hr
    simpa using hr.const_mul (|C| * ‖Φ f‖)
  refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨t, ht, hu, hs⟩ := ((h f (ε / 2) (half_pos hε)).and_eventually
    (small_unit.and (hC.eventually_lt_const (half_pos hε)))).exists
  have hd := orthogonal_decay hc hb (hq.trans hp.le) hu ho
  have hpow : t ^ (-q) * t ^ p = t ^ (p - q) := by
    rw [← Real.rpow_add hu.1]
    congr 1
    ring
  have hn : C * t ^ (-q) * ‖flow G Δ t (Φ f)‖ ≤ |C| * ‖Φ f‖ * t ^ (p - q) := by
    rw [← hpow]
    have h₀ := Real.rpow_nonneg hu.1.le (-q)
    calc
      _ ≤ |C| * t ^ (-q) * (t ^ p * ‖Φ f‖) := by
        gcongr
        exact le_abs_self C
      _ = _ := by ring
  linarith

/-- A functional which vanishes on a kernel is read by a vector. -/
theorem exists_reader {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (P : V →ₗ[ℝ] F) (ℓ : V →ₗ[ℝ] ℝ)
    (h : ∀ f, P f = 0 → ℓ f = 0) : ∃ v : F, ∀ f, ⟪v, P f⟫ = ℓ f := by
  have hker : ℓ ∈ (LinearMap.ker P).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator ℓ).mpr fun f hf => h f (LinearMap.mem_ker.mp hf)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
  obtain ⟨g, hg⟩ := hker
  refine ⟨(InnerProductSpace.toDual ℝ F).symm (LinearMap.toContinuousLinearMap g), fun f => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact LinearMap.congr_fun hg f

/-- The representing vector of a functional of degree q. -/
theorem HasDegree.exists_vector (h : HasDegree Φ ℓ q C) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hq : 0 ≤ q) (hf : FiniteDimensional ℝ (Band G Δ (q + 1))) :
    ∃ v ∈ Band G Δ q, ∀ f, ⟪v, Φ f⟫ = ℓ f := by
  obtain ⟨p, hqp, -, he⟩ := band_gap hc hb (lt_add_one q) hf
  have : FiniteDimensional ℝ (Band G Δ q) :=
    Submodule.finiteDimensional_of_le (band_mono (lt_add_one q).le)
  let P : Space G Δ →ₗ[ℝ] Band G Δ q := (Band G Δ q).orthogonalProjectionOnto.toLinearMap
  obtain ⟨v, hv⟩ := exists_reader (P.comp Φ) ℓ fun f hf => h.zero hc hb hq hqp (by
    rw [he]
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hf)
  refine ⟨v, v.property, fun f => (Eq.symm ?_).trans (hv f)⟩
  exact (Band G Δ q).inner_orthogonalProjectionOnto_eq_of_mem_left v (Φ f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
