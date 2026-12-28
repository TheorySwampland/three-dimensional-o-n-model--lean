module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Integer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet.Positive

/-! One annular pair, one adjacent overlap and one transverse translate
provide all the radial pairings. The wall estimate is imposed only
at the original integer resolutions and the unit radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {A : Annulus} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}
    {Δ k : ℝ} {μ : Spectrum}

theorem Shape.profile (h : Shape A Q Δ k) (hl : A.Converges Q)
    (ht : A.Transfer ν hS f hup) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (hk : 0 < k) (hr : Calibrated A Q k) :
    A.Profile Q (overlap A Q) := by
  have hpos {a : ℝ} (ha : 1 ≤ a) := h.positive_overlap hl ht hν hu hc hk ha
  refine ⟨?_,?_,?_,?_,fun _ ha => (h.align ha).mixed⟩
  · rw [overlap,real_inner_self_eq_norm_sq]
    exact tendsto_nhds_unique ((hl one_pos).norm.pow 2) h.aligned.norm_sq
  · intro b hb
    rcases le_total 1 b with he|he
    · exact hpos he
    rw [overlap,real_inner_comm,h.product hl hb one_pos,one_div]
    exact hpos ((one_le_inv₀ hb).mpr he)
  · intro a b ha hb
    rw [← h.product hl ha hb]
    exact (hl ha).inner (hl hb)
  · have hv := h.multiply hl ht hν hu hc one_le_two one_le_two
    rw [h.adjacent_eq hl,show (2:ℝ)*2 = 4 by norm_num] at hv
    rw [hv,show (k*k)^2 = k^4 by ring]
    exact hr

theorem Integer.selects (hi : Integer A ν hS f Q) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f)
    (h : Shape A Q Δ k) (hk : 0 < k) (hr : Calibrated A Q k) :
    A.Selects ν hS f Q (overlap A Q) ∧ overlap A Q 2 = k := by
  have hw := (hi.probe hν hf).wall hν hf hQ
  obtain ⟨_,ha,hl⟩ := hQ
  have hc := rounded_limit hν hS hf ha hl
  have hu := meshRadius_tendsto ha
  have hh := hw.transfer h hu hc.1
  have hv : A.Converges Q := h.converges hν hu hc hh
  refine ⟨⟨h.profile hv hh hν hu hc.1 hk hr,h.positive,?_⟩,h.adjacent_eq hv⟩
  intro v hvp hvs hvl
  exact ⟨id,strictMono_id,hw.transfer h hvs.tendsto_atTop hvl.1⟩

theorem Integer.measures (hi : Integer A ν hS f Q) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f)
    (h : Shape A Q Δ k) (hr : Calibrated A Q k)
    (d : Radial Q Δ μ) (hd : Singlet.Test d.K Δ k) :
    A.Selects ν hS f Q (overlap A Q) ∧ Annulus.Measures (overlap A Q) μ := by
  have hk := hd.positive d (cluster_wick hν hS hf hQ)
  obtain ⟨hs,he⟩ := hi.selects hν hf hQ h hk hr
  exact ⟨hs,(hs.test_iff hν hf hQ d).mp (by rwa [he])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
