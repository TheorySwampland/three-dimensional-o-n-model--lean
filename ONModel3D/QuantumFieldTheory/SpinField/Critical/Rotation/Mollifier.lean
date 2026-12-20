module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector
public import NonzeroQFT.RegularityLebesgue

/-! The product mollifier reads a single labelled word. Restrict to a
bounded region with a positive gap before applying differentiation, so
that diagonal mass and behaviour near the diagonal are irrelevant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Metric Set
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (configBump configBump_nonneg configBump_support configBump_mass configBump_le
    separatedConfigRegion isOpen_separatedConfigRegion injective_iUnion_separatedConfigRegion)

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {μ : FieldLaw N} {n : ℕ}

def mollify (M : MomentFamily N) (a : Fin n → Fin N) (m : ℕ) (x : Config 2 n) : ℝ :=
  (M n a (productTest (probes x m))).re

theorem mollify_permute (hm : RepresentsMoments μ M) (a : Fin n → Fin N)
    (π : Equiv.Perm (Fin n)) (m : ℕ) (x : Config 2 n) :
    mollify M (a ∘ π) m (x ∘ π) = mollify M a m x := by
  simp only [mollify,moment_product hm,Complex.ofReal_re,mixedMoment]
  apply integral_congr_ae
  filter_upwards with ω
  exact Equiv.prod_comp π (fun j => ω (componentTest (a j) (probes x m j)))

private theorem Represents.on_region (hd : Represents M K) (a : Fin n → Fin N) (k : ℕ) :
    Integrable ((separatedConfigRegion n (k+1) (radius k)).indicator (K n a)) volume := by
  let U := separatedConfigRegion n (k+1) (radius k)
  have hfinite : (volume : Measure (Config 2 n)) U < ⊤ := by
    apply (measure_mono (t := ball 0 ((k+1 : ℕ) : ℝ)) ?_).trans_lt measure_ball_lt_top
    exact fun y hy => by simpa only [mem_ball,dist_zero_right] using hy.1
  have H := hd (throughWord a) n
  simp only [throughWord_self] at H
  obtain ⟨C,hC⟩ := H.2.2.1 (k+1) (radius k) (radius_pos k)
  apply (integrable_indicator_iff (isOpen_separatedConfigRegion ..).measurableSet).2
  exact (integrableOn_const (C := (C:ℝ)) hfinite.ne).mono' H.1.aestronglyMeasurable
    (hC.mono fun y hy => by simpa only [Real.norm_of_nonneg (H.2.1 y)] using hy)

private theorem Represents.mollify_integral (hd : Represents M K) (a : Fin n → Fin N)
    (x : Config 2 n) (m : ℕ) {U : Set (Config 2 n)}
    (hs : closedBall x (radius m) ⊆ U) (hi : ∀ y ∈ U, Function.Injective y) :
    mollify M a m x = ∫ y, configBump x (radius m) (radius_pos m) y * U.indicator (K n a) y := by
  have hT := productTest_support (radius_pos m).le (probes_bump x m)
  have hc := (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport _) hT
  have H := hd (throughWord a) n
  simp only [throughWord_self] at H
  have he := H.2.2.2 (productTest (probes x m)) hc (by
    apply disjoint_left.mpr
    rintro y hy ⟨i,j,hij,h⟩
    exact hij (hi y (hs (hT hy)) h))
  unfold mollify
  rw [he.2]
  simp only [productTest_apply,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_comm]
  change configBump x (radius m) (radius_pos m) y * K n a y = _
  by_cases hy : configBump x (radius m) (radius_pos m) y = 0
  · rw [hy,zero_mul,zero_mul]
  rw [indicator_of_mem (hs (configBump_support _ _ _ hy))]

theorem Represents.ae_mollify (hd : Represents M K) (a : Fin n → Fin N) :
    ∀ᵐ x ∂volume, Tendsto (fun m => mollify M a m x) atTop (𝓝 (K n a x)) := by
  let U (k : ℕ) := separatedConfigRegion n (k+1) (radius k)
  have hu : {x : Config 2 n | Function.Injective x} = ⋃ k, U k :=
    injective_iUnion_separatedConfigRegion n
  have ht (k : ℕ) := NonzeroQFT.ae_tendsto_integral_ball_kernel
    (hd.on_region a k).locallyIntegrable
    (tendsto_nhdsWithin_iff.mpr ⟨radius_tendsto,Eventually.of_forall radius_pos⟩)
    (fun x m => configBump x (radius m) (radius_pos m)) ((8:ℝ)^n)
    (fun x m => configBump_mass _ _ _) (fun x m => configBump_support _ _ _)
    (fun x m y => by rw [abs_of_nonneg (configBump_nonneg _ _ _ _)]; exact configBump_le ..)
  filter_upwards [ae_all_iff.mpr ht,chart_ae n] with x hx hchart
  have hinj : x ∈ {x | Function.Injective x} := chart_injective hchart
  rw [hu] at hinj
  obtain ⟨k,hk⟩ := mem_iUnion.mp hinj
  obtain ⟨δ,hδ,hball⟩ := nhds_basis_closedBall.mem_iff.mp
    ((isOpen_separatedConfigRegion ..).mem_nhds hk)
  have hlim := hx k
  rw [indicator_of_mem hk] at hlim
  apply hlim.congr'
  filter_upwards [radius_tendsto.eventually_le_const hδ] with m hm
  exact (hd.mollify_integral a x m ((closedBall_subset_closedBall hm).trans hball)
    (fun y hy => show y ∈ {x | Function.Injective x} by
      rw [hu]; exact mem_iUnion.mpr ⟨k,hy⟩)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
