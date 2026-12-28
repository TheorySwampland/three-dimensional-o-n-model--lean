module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.AxisProfile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Physical

/-! Specialize the fixed-order tests to pairs of external legs.
Only the local averaging functions require a high-order input. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian
open Infrared (Dipole)
open Reheat (profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {ℓ : ℕ → ℕ}
    {P Q : FieldLaw 2} {η Δ : ℝ} {h : HeatedLimit ν S p (Unit.T ν) t ℓ Q P}

theorem DipoleData.Local.uniform {Y : ℝ → Set (DipoleData h)} {M : ℝ}
    (hy : DipoleData.Local Y M) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 < t)
    (hg : Relative (profile P)) :
    Marking.Uniform (fun s => (fun d : DipoleData h => d.marking hν hS hp hT ht hg) '' Y s) (max M 0) := by
  intro j
  obtain ⟨D,hD,hd⟩ := profile_probe hν hS hp h hT ht.le hg j
  obtain ⟨K,hK,hk⟩ := hy j
  have hb : K ≤ max K D := le_max_left _ _
  refine ⟨max K D,hK.trans_le hb,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with s hs hs' m hm
  obtain ⟨d,hd',rfl⟩ := hm
  obtain ⟨W,hw,he,hp'⟩ := hs d hd'
  have hq := hd _ (radius_pos (sub_ne_zero.mpr d.separated))
  have hs₀ := zero_lt_one.trans_le hs'
  refine ⟨W,⟨hw.integral,hw.unit,hw.nonneg,?_,hw.shrink⟩,he.trans hb,
    ⟨hq.smooth,fun x hx => (hq.bound x hx).trans ?_⟩,
    ⟨hp'.smooth,fun x hx => (hp'.bound x hx).trans ?_⟩⟩
  · intro x hx
    exact (hw.height x hx).mono fun _ hz =>
      hz.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  · exact (le_max_right _ _).trans (le_mul_of_one_le_right (hK.le.trans hb)
      (Real.one_le_rpow hs' (le_max_right _ _)))
  · exact mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le hs' (le_max_left _ _))
      (by positivity) (hK.le.trans hb)

variable {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {hp : p ≠ 0} {hT : Tendsto (Unit.T ν) atTop atTop} {ht : 0 < t}

theorem DipoleTests.fixedOrder {hg : Relative (profile P)}
    (hf : DipoleTests h hν hS hp hT ht hg Δ) :
    ∀ i, ∀ δ : ℝ, 0 < δ → FixedOrder ν t ℓ (localClass P Δ) i δ := by
  intro i δ hδ
  obtain ⟨j,Y,B,α,D,K,hY,hα,hK,hj⟩ := hf i δ hδ
  refine ⟨j,_,max B 0,α,D,K,hY.uniform hν hS hp hT ht hg,hα,hK,?_⟩
  filter_upwards [hj] with s hs
  obtain ⟨X,q,v,ready,hv,hc,hw⟩ := hs
  refine ⟨X,q,v,ready,hv,hc,fun z hz => ?_⟩
  obtain ⟨d,hd,hw'⟩ := hw z hz
  exact ⟨_,⟨d,hd,rfl⟩,hw'⟩

theorem DipoleTests.measured {hg : Reheat.Strict (profile P) η}
    (hf : DipoleTests h hν hS hp hT ht hg.relative Δ)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (ℓ i) t) atTop (𝓝 0))
    (hΔ : 0 < Δ) (he : 3/2-η ≤ 2*Δ)
    {H A : Dipole} (hH : H.Inside) (hi : Separated H) (hA : A.Outside) (ha : Separated A) :
    ∀ᶠ r : ℝ in atTop, ∃ (hr : 0 < r) (D : ℝ),
      0 < D ∧ 3/2-η ≤ 2*D ∧ Tests ν t ℓ P H A ⟨r,hr⟩ D :=
  Heat.measured hν hS hp h hT ht.le hz hg hΔ he hf.fixedOrder hH hi hA ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
