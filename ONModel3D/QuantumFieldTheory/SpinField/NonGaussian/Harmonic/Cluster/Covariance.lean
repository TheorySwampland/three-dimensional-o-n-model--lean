module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Cap

/-! Cancel the two axial normalizations in the centered prediction inequality. Only the price at a fixed enclosing radius remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal shift)
open Half (observable observable_map observable_local observable_cont)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t C D K : ℝ}
  {k l r R : ℕ} {q : Fin k → Label} {b : Fin k → Fin 2}
  {x : Fin k → Site} {y : Fin l → Site} {X : Config 2 k} {Y : Config 2 l}
  {a d : Site}

variable {p : Fin l → Label} {c : Fin l → Fin 2}

def Priced (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : Fin k → Label) (b : Fin k → Fin 2) (t B : ℝ) :=
  ∀ r : ℕ, t ≤ (r:ℝ) → Prediction.Cap ν.toMeasure (signals ν R q b r t) (4*r)
    ((norm ν R q)^2 * B)

theorem priced (h : Limit.Joint ν η f v) (ht : 0 < t) (ht' : t ≤ 1)
    (q : Fin k → Label) (b : Fin k → Fin 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in f, Priced ν (2^(v a)) q b (t*(2:ℝ)^v a) B := by
  obtain ⟨C,hC,hc⟩ := h.regular
  let D := C * (((Fintype.card (Fin (k+k)):ℝ)+1)/t)^Long.Profile.gain η
  have hp : 0 < D := by unfold D; positivity
  refine ⟨scale (Fin.append q q) (Real.sqrt D) D,
    Finset.prod_pos fun _ _ => Label.unit_pos _ (by positivity) hp,?_⟩
  filter_upwards [h.grows.eventually (hc.separated (ι := Fin (k+k)) ht ht'),h.selected]
    with a ha hs r hr
  exact cap h.free hr (ha hs) q b

theorem covariance_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : Fin k → Label) (b : Fin k → Fin 2) (x : Fin k → Site)
    (p : Fin l → Label) (c : Fin l → Fin 2) (y : Fin l → Site) :
    covariance (raw ν R q b x) (raw ν R p c y) ν.toMeasure =
      (norm ν R q * norm ν R p) *
        (Cartesian.lattice ν R (Fin.append q p) (Fin.append b c) (Fin.append x y) -
          Cartesian.lattice ν R q b x * Cartesian.lattice ν R p c y) := by
  have hx := (observable_cont ν R q b x).memLp_of_hasCompactSupport (μ := ν.toMeasure)
    (p := 2) (.of_compactSpace _)
  have hy := (observable_cont ν R p c y).memLp_of_hasCompactSupport (μ := ν.toMeasure)
    (p := 2) (.of_compactSpace _)
  unfold raw
  rw [covariance_const_mul_left,covariance_const_mul_right,← mul_assoc,covariance_eq_sub hx hy]
  refine congrArg (fun z => norm ν R q * norm ν R p * (z -
    Cartesian.lattice ν R q b x * Cartesian.lattice ν R p c y)) ?_
  exact integral_congr_ae (.of_forall fun σ => (Half.append ν R q b x p c y σ).symm)

theorem estimate (hν : IsFreeBoundaryState betaChi ν)
    (hK : 0 < K) (he : Prediction.Estimate (Spin 2) K)
    (hx : Fits a r t x) (hy : Fits d r t y)
    (hm : 0 < r) (hr : t ≤ r) (hd : ((4*r:ℕ):ℝ) ≤ dist a d)
    (hC : 0 < C) (hD : 0 < D) (hu : Priced ν R q b t C) (hv : Priced ν R p c t D) :
    |Cartesian.lattice ν R (Fin.append q p) (Fin.append b c) (Fin.append x y) -
      Cartesian.lattice ν R q b x * Cartesian.lattice ν R p c y| ≤
      K * ((4*r:ℕ):ℝ) / dist a d * Real.sqrt (C*D) := by
  have hn := norm_pos hν R q
  have hp := norm_pos hν R p
  have hs := he.predict (l := 4*r) hK (family hν R q b r t) (family hν R p c r t)
    (by positivity) (by omega) (by positivity) (by positivity) (hu r hr) (hv r hr)
    ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ hd
  rw [covariance_eq,abs_mul,abs_of_pos (mul_pos hn hp),mul_mul_mul_comm
    ((norm ν R q)^2) C ((norm ν R p)^2) D,← mul_pow,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity),mul_left_comm _ (norm ν R q * norm ν R p)] at hs
  exact (mul_le_mul_iff_right₀ (mul_pos hn hp)).mp hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster
end
