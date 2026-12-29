module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Collar.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Bound

/-! The compression panel fits in a compact annulus strictly inside the
open magnetic shell. All its scores refer to one weak limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Adjacent

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
  {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
  {l : Filter ℕ} {X : ℕ → Bond.Observable} {w : Magnetic Q} {r a B d : ℝ}

open StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report
open Recovery.Block
open Recovery.Cell (Row)
open QFTInfra.Foundation (Point)
open Recovery.Prediction (row measurable_row)
open Barrier.Limit (response_test score_eq perturb)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (ht : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hk : l ≤ atTop) (hX : ∀ᶠ i in l, Gap.Report.Test (X i) 1)
    (hw : Weak hS f hu l (fun i => vector ν (X i)) w)

include hS ht hl hk hX hw

theorem compressed {U : Set (Point 2)} {C : ℝ}
    (hs : Smooth.Net (shell (4*r)) ν S (probeUnit ν S f))
    (hU : IsCompact U) (hsub : U ⊆ (shell (4*r))) (m : ℕ) (hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ i in l, ∀ W : Prediction.Sample U (reciprocal (u i) (hu i))
      (probeUnit ν S f (reciprocal (u i) (hu i))) C m,
      ∀ q : (Fin m → ℝ) → ℝ, Gap.Report.Test q 1 →
        let G := W.value White.noise q
        2 * (∫ σ, X i σ * G σ ∂ν.toMeasure) - (∫ σ, G σ * G σ ∂ν.toMeasure) ≤ ‖Collar.project (4*r) w‖^2 + d := by
  let z := probeUnit ν S f
  let a := fun i => reciprocal (u i) (hu i)
  have hv : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have ha := NonGaussian.Ratio.tendsto_atBot_of_vanishing hv
  obtain ⟨b,hb⟩ := Recovery.Block.generates (shell (4*r)) Q
  obtain ⟨e,he,hcmp⟩ := Recovery.Prediction.compare White.noise_ac m
    (by positivity : 0 < d / 2 / (2 * (1:ℝ) + 2))
  obtain ⟨j,hj⟩ := (Prediction.window hS ha hl hb hs hU hsub hC he).exists
  filter_upwards [score_uniform hl hk hX hw hb j (half_pos hd), Filter.Eventually.filter_mono hk hj,hX]
    with i hrow hi hx W q hq
  choose g hg using fun k => hi W.sites W.inside (W.weight k) (W.bound k) (W.color k)
  let A (x : Row j) (k : Fin m) := g k x
  let v := Gap.Report.smooth White.noise q ∘ A
  have hv' (x : Row j) : |v x| ≤ 1 := (Gap.Report.smooth_test White.noise hq).2 (A x)
  have hm : Measurable (A ∘ row b j S z (a i)) :=
    (measurable_of_finite A).comp (measurable_row hS b j z _)
  have hw' := W.test (noise := White.noise) hq
  dsimp only
  rw [← score_eq ν.toMeasure hx hw']
  exact perturb ν.toMeasure zero_le_one hx hw' (response_test hS b z (a i) v hv')
    (hcmp ν.toMeasure W.continuous.measurable hm hg q hq) (hrow v hv')

include hν hf in
theorem bound (hi : ∀ᶠ i in l, DependsOn (X i) (inner (u i) : Set Site))
    (hr : 3/16 < r) (hr' : r < 1/4) (hd : 0 < d) :
    ∀ᶠ i in l, copyPair ν (width 1 (u i)) (X i) (X i) ≤ ‖Collar.project (4*r) w‖^2 + d := by
  let a := fun i => reciprocal (u i) (hu i)
  have hv : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have ha := NonGaussian.Ratio.tendsto_atBot_of_vanishing hv
  have ho : IsOpen (shell (4*r)) := isOpen_Ioo.preimage Collision.radius_continuous
  obtain ⟨hs,hp,hW,hR,K,hK,hk'⟩ := physical hν hS hf ho
  obtain ⟨M,hM,hm⟩ := Collar.panel hν hr hr' (half_pos hd)
  obtain ⟨m,C,hC,ht'⟩ := Compression.uniform hν hp hW hR (Collar.compact_set r) hM
    (by positivity : 0 < d/2/2/(2*(1:ℝ)+2)) hK
  have hq := compressed hS ht hl hk hX hw hs (Collar.compact_set r) (Collar.inside hr hr') m hC
    (half_pos (half_pos hd))
  filter_upwards [Filter.Eventually.filter_mono hk (ht.eventually hm),Filter.Eventually.filter_mono hk (ha.eventually hk'),
    Filter.Eventually.filter_mono hk (ha.eventually ht'),hq,hX,hi] with i hi' hj hl' hqi hx hy
  obtain ⟨Y,hy',hz,he⟩ := hi' (hu i)
  obtain ⟨W,_,hcomp⟩ := hl' _ hj Y hy' hz
  obtain ⟨q,hg,hg'⟩ := he _ hx hy
  obtain ⟨p,hp',he'⟩ := hcomp q hg
  have hG := (Gaussian.smooth_test hg).comp
    (White.Predict.continuous_vector (Recovery.Panel.mass ν (a i)) Y).measurable
  have hH := W.test (noise := White.noise) hp'
  have hscore := (score_eq ν.toMeasure hx hH).trans_le (hqi W p hp')
  have hh := perturb ν.toMeasure zero_le_one hx hG hH he' hscore
  refine hg'.trans ?_
  exact (add_le_add ((score_eq ν.toMeasure hx hG).symm.trans_le hh) le_rfl).trans_eq
    (by rw [add_assoc, add_halves])
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Adjacent
end
