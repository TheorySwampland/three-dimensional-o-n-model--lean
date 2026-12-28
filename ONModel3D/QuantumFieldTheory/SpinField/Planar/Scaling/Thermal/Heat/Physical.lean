module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Measured

/-! One-sided dipole transfer with a concrete hierarchy of weighted
neutral words. The external profile is controlled by its reflected
two-point secants. The remaining high-order probes involve the local
heat window, the signed angular perturbation and the magnetic column
recurrences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian
open Infrared (Dipole Cubic)
open Reheat (profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {ℓ : ℕ → ℕ}
    {P Q : FieldLaw 2} {η Δ : ℝ}

/-- All heat marks in these tests use the original realization and
are tied to their physical two-leg words. The magnetic classes are
explicitly fixed by the heated limit. -/
def DipoleTests (h : HeatedLimit ν S p (Unit.T ν) t ℓ Q P)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : Tendsto (Unit.T ν) atTop atTop)
    (ht : 0 < t) (hg : Relative (profile P)) (Δ : ℝ) : Prop :=
  ∀ i : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ (j : ℕ) (Y : ℝ → Set (DipoleData h)) (B α D K : ℝ),
      DipoleData.Local Y B ∧ 0 < α ∧ 1 ≤ K ∧
      ∀ᶠ s : ℝ in atTop, ∃ (X : Type) (q v : X → ℝ) (ready : X → Prop),
        localClass P Δ i s ⊆ Set.range v ∧ Cluster q v ready s α D K (s ^ (-(11:ℝ))) ∧
        ∀ z, ready z → ∃ d ∈ Y s, ∃ w ∈ localClass P Δ j s, ∃ L,
          Nonempty (Trial (d.marking hν hS hp hT ht hg) s (s ^ (min δ 1)) w L) ∧
          Nonempty (Contraction (v z) L (s ^ (min δ 1)) (s ^ (-(11:ℝ))))

variable {h : HeatedLimit ν S p (Unit.T ν) t ℓ Q P}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {hp : p ≠ 0} {hT : Tendsto (Unit.T ν) atTop atTop} {ht : 0 < t}
    {hg : Reheat.Strict (profile P) η}

theorem DipoleTests.hierarchy (hf : DipoleTests h hν hS hp hT ht hg.relative Δ)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (ℓ i) t) atTop (𝓝 0))
    (hΔ : 0 < Δ) (he : 3/2-η ≤ 2*Δ) : Hierarchy (localClass P Δ) 2 := by
  obtain ⟨C,hC,hc⟩ := pairCost_of_strict hg (Reheat.kernel_radial hν hS hp h hT ht.le hz) hΔ he
  refine Hierarchy.of_cluster
    (fun i => (localClass_columns P Δ i).coarse hν hS hp h hT ht.le hg.relative hC.le hc)
    (fun i δ hδ => ?_)
  obtain ⟨j,Y,B,α,D,K,hY,hα,hK,hj⟩ := hf i δ hδ
  refine ⟨j,_,B,α,D,K,hY.budget hν hS hp hT ht hg.relative,hα,hK,?_⟩
  filter_upwards [hj,eventually_ge_atTop 1] with s hs hs'
  obtain ⟨X,q,v,ready,hv,hc',hw⟩ := hs
  refine ⟨X,q,v,ready,hv,hc',fun z hz' => ?_⟩
  obtain ⟨d,hd,w,hw,L,⟨tr⟩,⟨ct⟩⟩ := hw z hz'
  exact ⟨d.point,⟨d,hd,rfl⟩,w,hw,ct.transfer tr hs'⟩

theorem DipoleTests.control (hf : DipoleTests h hν hS hp hT ht hg.relative Δ)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (ℓ i) t) atTop (𝓝 0))
    (hΔ : 0 < Δ) (he : 3/2-η ≤ 2*Δ)
    {H A : Dipole} (hH : H.Inside) (hw : H.Admissible) (hi : Separated H)
    (hA : A.Outside) (ha : Separated A) :
    ∀ᶠ r : ℝ in atTop, Control (Infrared.covariance P (profile P) H A r) := by
  have hh := hf.hierarchy (hg := hg) hz hΔ he
  filter_upwards [base_subset hν hS hp h hT ht.le hz hg.relative hH hi hA ha,
    eventually_gt_atTop 0] with r hb hr
  obtain ⟨i,hb'⟩ := hb hr
  have hd := readings_of_heated hν hS hp h hT ht.le hz hg.relative hH hi.apart hA ha hr
  have hs := smearing_of_readings (vanishing_reciprocal h.strict h.pos) hS h.heated
    hg.relative hw ha hr hd
  refine control_of_smearing (i := i) (L := fun s γ u =>
      profile P (s * separation u) * pointResponse P ⟨r,hr⟩ s γ u)
    hg.relative ha hr hh ⟨hs.formula,?_⟩
  filter_upwards [hs.admissible,hb'] with s hs' hb'' γ u hu
  exact hb'' Δ (hs' γ u hu)


theorem DipoleTests.dyadic (hf : DipoleTests h hν hS hp hT ht hg.relative Δ)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (ℓ i) t) atTop (𝓝 0))
    (hΔ : 0 < Δ) (he : 3/2-η ≤ 2*Δ)
    {H A : Dipole} (hH : H.Inside) (hw : H.Admissible) (hi : Separated H)
    (hA : A.Outside) (ha : Separated A) :
    ∀ᶠ r : ℝ in atTop, ∀ R > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      Infrared.covariance P (profile P) H A r ((2:ℝ)^j * R) ≤
        C * ((2:ℝ)^j * R)^(-(47:ℝ)/16) := by
  filter_upwards [hf.control (hg := hg) hz hΔ he hH hw hi hA ha,
    eventually_gt_atTop 0] with r hc hr R hR
  exact dyadic_upper hr hR hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
