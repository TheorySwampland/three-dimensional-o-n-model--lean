module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! Local integer measurements and arbitrary real spacings. All
separated windows, including the lower orders, have vanishing measured
residual as soon as the high even tests hold on one patch per word
at positive integer lengths. The exponent may depend on the cluster. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter NonGaussian ConformalFieldTheory
open QFTInfra.Foundation
open UniqueCFT (timeWardVariation exists_timeWardVariation)
open UniqueCFT.Tube (ordered_injective ordered_nonempty)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {n : ℕ} {Δ : ℝ} {f u v : Fin n → RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem residual_zero (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ) (l : Fin n → Fin 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hd : FirstZero.Ball.Separate f)
    (hu : ∀ i x, u i x = timeWardVariation 0 (f i) x)
    (hv : ∀ i x, v i x = timeWardVariation 1 (f i) x) :
    Lattice.residual Q p l f u v = 0 := by
  obtain ⟨_, _, hr, hk, ha⟩ := Magnetic.reconstructs hν hS hp hQ
  have hw : Ward.TestedOn Q Δ l Set.univ :=
    Ward.testedOn_of_zero hr.1 hk l fun x _ => (Ward.of_conformal ha hc n l).everywhere (ha n l) x
  choose g hg using fun i => exists_timeWardVariation Δ (f i) (hf i)
  rw [Lattice.residual_eq hr.1 (Selection.Observation.rate_eq_neg hν hS hp hQ hs) l hu hv hg]
  exact hw f hf hd (fun _ _ => Set.mem_univ _) g hg

theorem residual_limit
    (hc : ∀ Q ∈ clusterLaws ν S p, ∃ Δ, Scales Q Δ ∧ Conformal (Magnetic.kernel Q) Δ)
    (l : Fin n → Fin 2) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hd : FirstZero.Ball.Separate f)
    (hu : ∀ i x, u i x = timeWardVariation 0 (f i) x)
    (hv : ∀ i x, v i x = timeWardVariation 1 (f i) x) :
    Tendsto (fun a => Lattice.residual (law ν S (probeUnit ν S p) a) p l f u v) atBot (𝓝 0) := by
  apply tendsto_of_seq_tendsto
  intro a ha
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  have hvk : Vanishing (a ∘ k) := tendsto_spacing_zero.comp (ha.comp hk)
  obtain ⟨j, Q, hj, hl, _⟩ := probe_extract hν hS hp hvk
  have hQ : Q ∈ clusterLaws ν S p := ⟨_, hvk.subseq hj, hl.1⟩
  obtain ⟨_, hs, h⟩ := hc Q hQ
  refine ⟨j, ?_⟩
  exact (residual_zero hν hS hp hQ hs h l hf hd hu hv) ▸ Lattice.tendsto_residual hl l p f u v

theorem measured_iff :
    Measured ν S p ↔
      ∀ Q ∈ clusterLaws ν S p, ∃ Δ, Scales Q Δ ∧ Conformal (Magnetic.kernel Q) Δ := by
  refine ⟨fun hw Q hQ => ⟨_, (hw.primary hν hS hp hQ).2⟩, ?_⟩
  intro hc n _ _ l
  obtain ⟨x, hx⟩ := ordered_nonempty n
  refine ⟨x, Set.univ, ordered_injective hx, Filter.univ_mem, ?_⟩
  intro f hf hd _ u v hu hv
  have ha := vanishing_reciprocal (r := Nat.succ) (fun _ _ h => Nat.succ_lt_succ h) Nat.succ_pos
  exact (residual_limit hν hS hp hc l hf hd hu hv).comp (Ratio.tendsto_atBot_of_vanishing ha)

theorem Measured.residual (hw : Measured ν S p)
    (l : Fin n → Fin 2) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hd : FirstZero.Ball.Separate f)
    (hu : ∀ i x, u i x = timeWardVariation 0 (f i) x)
    (hv : ∀ i x, v i x = timeWardVariation 1 (f i) x) :
    Tendsto (fun a => Lattice.residual (law ν S (probeUnit ν S p) a) p l f u v) atBot (𝓝 0) :=
  residual_limit hν hS hp ((measured_iff hν hS hp).mp hw) l hf hd hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
