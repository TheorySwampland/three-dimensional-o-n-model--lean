module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Conformal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Similarity

/-! A measured high-order Ward test at an arbitrary magnetic cluster.
The measured coefficient is first read without any dilation law.
Four-point clustering then fixes the two-point power, including the
exponent measured by the original probe. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter NonGaussian ConformalFieldTheory
open Selection.Observation (rate)
open UniqueCFT (exists_timeWardVariation)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {η Δ : ℝ} {M : MomentFamily 2} {X : ℕ → FieldLaw 2}

theorem tested_at_rate {n : ℕ} {l : Fin n → Fin 2} (hm : RepresentsMoments Q M)
    (hl : HasFieldLimit atTop X Q) (h : Lattice.Tested X p l) :
    Ward.Tested Q (-rate Q p) l := by
  obtain ⟨x, U, hx, hu, ht⟩ := h
  refine ⟨x, U, hx, hu, ?_⟩
  intro f hf hd hU g hg
  choose u ha using fun i => exists_timeWardVariation 0 (f i) (hf i)
  choose v hb using fun i => exists_timeWardVariation 1 (f i) (hf i)
  exact (Lattice.residual_eq hm (neg_neg (rate Q p)).symm l ha hb hg).symm.trans
    (tendsto_nhds_unique (Lattice.tendsto_residual hl l p f u v) (ht f hf hd hU u v ha hb))

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hg hν hS hp hQ

theorem Growth.primary_of_tested
    (hw : ∀ n, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2, Ward.Tested Q Δ l) :
    Scales Q Δ ∧ Conformal (Magnetic.kernel Q) Δ := by
  obtain ⟨_, _, hr, hk, ha⟩ := Magnetic.reconstructs hν hS hp hQ
  have hh : Higher Q Δ := fun n hn he l _ hx r =>
    Projection.homogeneous hr hk ha l ((hw n hn he l).germ hr.1 hk) hx r.property
  have hs := hg.scales_of_even hν hS hp hQ hh
  exact ⟨hs, Ward.of_tested hr hk ha hs (cluster_orthogonal hν hS hQ) hw⟩

theorem Growth.primary_of_measurement (hl : HasFieldLimit atTop X Q)
    (hw : Lattice.Vanishes X p) :
    -rate Q p = Law.dimension p Q ∧ Scales Q (Law.dimension p Q) ∧
      Conformal (Magnetic.kernel Q) (Law.dimension p Q) := by
  obtain ⟨_, _, hr, _⟩ := Magnetic.reconstructs hν hS hp hQ
  have hw' (n : ℕ) (hn : 4 ≤ n) (he : Even n) (l : Fin n → Fin 2) :=
    tested_at_rate hr.1 hl (hw n hn he l)
  obtain ⟨hs, hc⟩ := hg.primary_of_tested hν hS hp hQ hw'
  rw [Law.dimension_eq hν hS hp hQ hs]
  exact ⟨rfl, hs, hc⟩

theorem Growth.measurement_iff (hl : HasFieldLimit atTop X Q) :
    Lattice.Vanishes X p ↔ ∃ Δ, Conformal (Magnetic.kernel Q) Δ := by
  refine ⟨fun h => ⟨_, (hg.primary_of_measurement hν hS hp hQ hl h).2.2⟩, ?_⟩
  rintro ⟨Δ, hc⟩
  obtain ⟨_, _, hr, hk, _⟩ := Magnetic.reconstructs hν hS hp hQ
  exact (Lattice.vanishes_iff hν hS hp hQ (hg.scales_of_conformal hν hS hp hQ hc) hl).mpr
    (Patch.of_conformal hr.1 hk hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
