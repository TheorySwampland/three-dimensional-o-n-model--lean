module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Band.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Experiment

/-! The weak tube derivative and the fixed-ratio vacuum estimate
supply the signed latitude limit. The angular discretization is
removed separately at each fixed source strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Band

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Ratio (Measurement radius Averaged)


variable {S : Finset Sweep.Site → ℝ} {r : ℕ → ℝ} {I : Set ℝ} {η : Point → ℝ}
    {U : ℝ → ℝ → ℝ} {τ : Response} {T q M A : ℝ}

/-- A statement about one short tube compared to its initial disk. -/
def Variation (η : Point → ℝ) (U : ℝ → ℝ → ℝ) (τ : Response) (T : ℝ) : Prop :=
  (∀ᶠ h in 𝓝[>] (0:ℝ), Integrable (motion η U τ T h)) ∧
    Tendsto (fun h => ∫ z, motion η U τ T h z) (𝓝[>] (0:ℝ)) (𝓝 0)

theorem twice : Tendsto (fun n => 2 * Loop.arc n) atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,(eventually_gt_atTop 0).mono fun n hn => mul_pos two_pos (Lattice.angle_pos hn)⟩
  simpa using (arc_tendsto.mono_right nhdsWithin_le_nhds).const_mul 2

theorem add_vacuum (hw : Weight η) (q : ℝ) (hu : Integrable (latitude η (U T))) :
    (∫ z, latitude η (fun s => q + U T s) z) = 2*q + ∫ z, latitude η (U T) z := by
  obtain ⟨ha,hb⟩ := hw.cancel q 0
  rw [← hb, ← integral_add ha hu]
  refine integral_congr_ae (.of_forall fun z => ?_)
  unfold latitude
  ring

variable (a : Measurement S r I)

theorem of_vacuum (hs : StripEntropy S M)
    (h₁ : Tendsto (fun n => ∫ z, a.vacuum η n z) atTop (𝓝 (2*q)))
    (hw : Weight η) (hp : tsupport η ⊆ patch) (hi : MapsTo radius (tsupport η) I)
    (hu : Integrable (latitude η (U T))) (hv : Variation η U τ T) :
    Tendsto (fun n => ∫ z, circle (coarse a η U τ) (entry a η τ) T n z) atTop
      (𝓝 (∫ z, latitude η (fun s => q + U T s) z)) := by
  have h₂ := ((hv.2.comp twice).const_mul (2:ℝ)).sub (hv.2.comp arc_tendsto)
  have hh := (h₁.add_const (∫ z, latitude η (U T) z)).sub h₂
  rw [mul_zero,sub_zero,sub_zero,← add_vacuum hw q hu] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0,twice.eventually hv.1,arc_tendsto.eventually hv.1]
    with n hn he hf
  have hg := a.integrable_vacuum hs.site hw hp hi hn
  have hsum := hg.add hu
  have hdiff := (he.const_mul 2).sub hf
  simp only [Pi.add_def, Pi.sub_def] at hsum hdiff
  simp only [Function.comp_apply]
  rw [← integral_add hg hu, ← integral_const_mul, ← integral_sub (he.const_mul _) hf,
    ← integral_sub hsum hdiff]
  exact integral_congr_ae (.of_forall fun z => (identity a η U τ T z hn).symm)

theorem limit (hs : StripEntropy S M) (ha : a.Budget A) (hq : Averaged I a.reading q)
    (hw : Weight η) (hp : tsupport η ⊆ patch) (hi : MapsTo radius (tsupport η) I)
    (hnn : 0 ≤ η) (hu : Integrable (latitude η (U T))) (hv : Variation η U τ T) :
    Tendsto (fun n => ∫ z, circle (coarse a η U τ) (entry a η τ) T n z) atTop
      (𝓝 (∫ z, latitude η (fun s => q + U T s) z)) :=
  of_vacuum a hs (a.vacuum_limit hs ha hq hw hp hi hnn) hw hp hi hu hv

theorem latitude_limit (hs : StripEntropy S M) (ha : a.Budget A) (hq : Averaged I a.reading q)
    (hw : Weight η) (hp : tsupport η ⊆ patch) (hi : MapsTo radius (tsupport η) I)
    (hnn : 0 ≤ η) {f : ℝ} (he : Expansion η U f)
    (hv : ∀ᶠ T in atTop, Variation η U τ T) :
    LatitudeLimit η (coarse a η U τ) (entry a η τ) (fun T s => q + U T s) := by
  obtain ⟨_,_,_,hc⟩ := he
  filter_upwards [hc,hv] with T ht hv'
  exact (limit a hs ha hq hw hp hi hnn ht.2.1 hv').comp
    (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Band
end
