module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Conformal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Similarity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Parity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Higher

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

include hν hS hp hQ

/-- The measured exponent removes the possible diagonal contact. Only
the homogeneous high even words have to be checked. -/
theorem scales_at_rate (hh : Higher Q (-rate Q p)) :
    Scales Q (-rate Q p) := by
  have he : ∃ d, Scales Q d := by
    apply (Selection.Observation.scales_iff_kernel hν hS hp hQ).mpr
    intro k l x hx r
    rcases Nat.even_or_odd k with he | ho
    · by_cases hk : 4 ≤ k
      · simpa only [neg_mul_neg] using hh k hk he l x hx r
      have h02 : k = 0 ∨ k = 2 := by obtain ⟨a, ha⟩ := he; omega
      rcases h02 with rfl | rfl
      · have hu : r.val • x = x := by funext i; exact Fin.elim0 i
        simp [hu]
      simpa only [Nat.cast_ofNat, neg_mul_neg] using pair_scale
        (fun i j _ _ => pair_of_even hν hS hp hQ hh i j) l x hx r
    obtain ⟨_, _, hr, hk, _⟩ := Magnetic.reconstructs hν hS hp hQ
    have hz := Stress.Color.kernel_odd (cluster_orthogonal hν hS hQ) hr.1 hk l ho
    have hi : Function.Injective (r.val • x) := fun _ _ e =>
      hx (smul_right_injective _ r.property.ne' e)
    rw [hz _ hi, hz x hx, mul_zero]
  obtain ⟨d, hd⟩ := he
  rwa [Selection.Observation.rate_eq_neg hν hS hp hQ hd, neg_neg]

private theorem primary_of_tested_aux (hs : Higher Q Δ → Scales Q Δ)
    (hw : ∀ n, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2, Ward.Tested Q Δ l) :
    Scales Q Δ ∧ Conformal (Magnetic.kernel Q) Δ := by
  obtain ⟨_, _, hr, hk, ha⟩ := Magnetic.reconstructs hν hS hp hQ
  have hh : Higher Q Δ := fun n hn he l _ hx r =>
    Projection.homogeneous hr hk ha l ((hw n hn he l).germ hr.1 hk) hx r.property
  have hs := hs hh
  exact ⟨hs, Ward.of_tested hr hk ha hs (cluster_orthogonal hν hS hQ) hw⟩

include hg in
theorem Growth.primary_of_tested
    (hw : ∀ n, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2, Ward.Tested Q Δ l) :
    Scales Q Δ ∧ Conformal (Magnetic.kernel Q) Δ :=
  primary_of_tested_aux hν hS hp hQ (hg.scales_of_even hν hS hp hQ) hw

theorem primary_at_rate
    (hw : ∀ n, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2, Ward.Tested Q (-rate Q p) l) :
    Scales Q (-rate Q p) ∧ Conformal (Magnetic.kernel Q) (-rate Q p) :=
  primary_of_tested_aux hν hS hp hQ (scales_at_rate hν hS hp hQ) hw

/-- No growth or prior scale invariance is assumed at the cluster. -/
theorem primary_of_measurement (hl : HasFieldLimit atTop X Q)
    (hw : Lattice.Vanishes X p) :
    -rate Q p = Law.dimension p Q ∧ Scales Q (Law.dimension p Q) ∧
      Conformal (Magnetic.kernel Q) (Law.dimension p Q) := by
  obtain ⟨_, _, hr, _⟩ := Magnetic.reconstructs hν hS hp hQ
  have hw' (n : ℕ) (hn : 4 ≤ n) (he : Even n) (l : Fin n → Fin 2) :=
    tested_at_rate hr.1 hl (hw n hn he l)
  obtain ⟨hs, hc⟩ := primary_at_rate hν hS hp hQ hw'
  rw [Law.dimension_eq hν hS hp hQ hs]
  exact ⟨rfl, hs, hc⟩

theorem measurement_iff (hl : HasFieldLimit atTop X Q) :
    Lattice.Vanishes X p ↔ ∃ Δ, Scales Q Δ ∧ Conformal (Magnetic.kernel Q) Δ := by
  refine ⟨fun h => ⟨_, (primary_of_measurement hν hS hp hQ hl h).2⟩, ?_⟩
  rintro ⟨Δ, hs, hc⟩
  obtain ⟨_, _, hr, hk, _⟩ := Magnetic.reconstructs hν hS hp hQ
  exact (Lattice.vanishes_iff hν hS hp hQ hs hl).mpr (Patch.of_conformal hr.1 hk hc)

include hg in
theorem Growth.measurement_iff (hl : HasFieldLimit atTop X Q) :
    Lattice.Vanishes X p ↔ ∃ Δ, Conformal (Magnetic.kernel Q) Δ := by
  refine ⟨fun h => ⟨_, (primary_of_measurement hν hS hp hQ hl h).2.2⟩, ?_⟩
  rintro ⟨Δ, hc⟩
  obtain ⟨_, _, hr, hk, _⟩ := Magnetic.reconstructs hν hS hp hQ
  exact (Lattice.vanishes_iff hν hS hp hQ (hg.scales_of_conformal hν hS hp hQ hc) hl).mpr
    (Patch.of_conformal hr.1 hk hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
