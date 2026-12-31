module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Collar.Bound

/-! An upper bound for the rounded prediction from any shell whose
inner radius lies sufficiently close to the target radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction Planar Planar.Scaling Thermal
open NonGaussian (betaChi)
open Stress.Fixed Stress.Fixed.Construction.Displacement.Report
open Recovery.Block
open Bond (Magnetic width copyPair)
open Bond.Single (vector shell)
open Bond.Single.Barrier (inner physical)
open Bond.Single.Barrier.Compact (Weak)
open Bond.Single.Barrier.Limit (score_eq perturb)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {s t : Spacing}
    {l : Filter ℕ} {X : ℕ → Bond.Observable} {w : Magnetic Q} {d : ℝ}

theorem compress (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (ht : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hk : l ≤ atTop) (hs : 3*t.val/4 < s.val) (hs' : s.val < t.val)
    (hX : ∀ᶠ i in l, Gap.Report.Test (X i) 1)
    (hw : Weak hS f hu l (fun i => vector ν (X i)) w)
    (hi : ∀ᶠ i in l, DependsOn (X i) (inner ⌊t.val*(u i:ℝ)⌋₊ : Set Site)) (hd : 0 < d) :
    ∀ᶠ i in l, copyPair ν (width 1 ⌊t.val*(u i:ℝ)⌋₊) (X i) (X i) ≤
      ‖Bond.Single.Collar.project s.val w‖^2 + d := by
  let r := s.val / (4*t.val)
  have ht' : 0 < t.val := t.property
  have hr : 3/16 < r := (lt_div_iff₀ (by positivity : 0 < 4*t.val)).mpr (by linarith only [hs])
  have hr' : r < 1/4 := (div_lt_iff₀ (by positivity : 0 < 4*t.val)).mpr (by linarith only [hs'])
  have heq : s.val = 4*(r*t.val) := by unfold r; field_simp
  rw [heq]
  let a := fun i => reciprocal (u i) (hu i)
  have hv : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have ha := NonGaussian.Ratio.tendsto_atBot_of_vanishing hv
  obtain ⟨U,hU,hsub,M,hM,hm⟩ := panel hν t hr hr' (half_pos hd)
  have ho : IsOpen (shell (4*(r*t.val))) := isOpen_Ioo.preimage Collision.radius_continuous
  obtain ⟨hsm,hp,hW,hR,K,hK,hk'⟩ := physical hν hS hf ho
  obtain ⟨m,C,hC,hc⟩ := Compression.uniform hν hp hW hR hU hM
    (by positivity : 0 < d/2/2/(2*(1:ℝ)+2)) hK
  have hq := Bond.Single.Barrier.Compact.Adjacent.compressed hS ht hl hk hX hw hsm hU hsub m hC
    (half_pos (half_pos hd))
  filter_upwards [Filter.Eventually.filter_mono hk (ht.eventually hm),
    Filter.Eventually.filter_mono hk (ha.eventually hk'),
    Filter.Eventually.filter_mono hk (ha.eventually hc),hq,hX,hi] with i hi' hj hl' hqi hx hy
  obtain ⟨Y,hy',hz,he⟩ := hi' (hu i)
  obtain ⟨W,_,hcomp⟩ := hl' _ hj Y hy' hz
  obtain ⟨q,hg,hg'⟩ := he _ hx hy
  obtain ⟨p,hp',he'⟩ := hcomp q hg
  have hG := (Gaussian.smooth_test hg).comp
    (White.Predict.continuous_vector (Recovery.Panel.mass ν (a i)) Y).measurable
  have hH := W.test (noise := White.noise) hp'
  have hscore := (score_eq ν.toMeasure hx hH).trans_le (hqi W p hp')
  have hh := perturb ν.toMeasure zero_le_one hx hG hH he' hscore
  exact hg'.trans ((add_le_add ((score_eq ν.toMeasure hx hG).symm.trans_le hh) le_rfl).trans_eq
    (by rw [add_assoc,add_halves]))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
