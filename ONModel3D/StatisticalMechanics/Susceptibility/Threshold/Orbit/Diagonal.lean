module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.End
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Diagonal

/-! A diverging range of offsets on the original sequence. The mesh at
a moving offset converges to any prescribed limit of the corresponding
orbit points. The construction works without a metric on the law space. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter Set TopologicalSpace
open QuantumFieldTheory.SpinField.Planar.Scaling.Equator
open QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Recovery (slow_index)
open scoped Topology

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [MetrizableSpace Z]
  {Y : ℝ → X} {K : Set X} {z : X → Z} {P : ℕ → X} {a : ℕ → ℕ → ℝ}
  {i k J : ℕ → ℕ}

/-- `a i k` is log inverse spacing in lattice row `i` at offset `k`. -/
structure Track (Y : ℝ → X) (a : ℕ → ℕ → ℝ) (P : ℕ → X) (J : ℕ → ℕ) : Prop where
  late : ∀ i k : ℕ → ℕ, Tendsto i atTop atTop → (∀ᶠ r in atTop, k r ≤ J (i r)) →
    Tendsto (fun r => a (i r) (k r)) atTop atTop
  follow : ∀ i k : ℕ → ℕ, Tendsto i atTop atTop → (∀ᶠ r in atTop, k r ≤ J (i r)) →
    ∀ Q, Tendsto (P ∘ k) atTop (𝓝 Q) →
    Tendsto (fun r => Y (a (i r) (k r))) atTop (𝓝 Q)

theorem Track.shorten (h : Track Y a P J) {j : ℕ → ℕ} (hle : ∀ r, j r ≤ J r) :
    Track Y a P j :=
  ⟨fun i k hi hk => h.late i k hi (hk.mono fun _ hr => hr.trans (hle _)),
    fun i k hi hk => h.follow i k hi (hk.mono fun _ hr => hr.trans (hle _))⟩

theorem track (hc : Trajectory Y K) (hz : Continuous z) (hinj : Function.Injective z)
    (ha : ∀ j, Tendsto (fun r => a r j) atTop atTop)
    (hp : ∀ j, Tendsto (fun r => Y (a r j)) atTop (𝓝 (P j))) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧ Track Y a P J := by
  let := metrizableSpaceMetric Z
  obtain ⟨ε,_,hε,hεt⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hs (n : ℕ) : ∀ᶠ r in atTop, ∀ j ∈ Finset.Iic n,
      (n:ℝ) ≤ a r j ∧ dist (z (P j)) (z (Y (a r j))) < ε n := by
    rw [eventually_all_finset]
    intro j _
    filter_upwards [(ha j).eventually_ge_atTop (n:ℝ),
      Metric.tendsto_nhds.mp ((hz.tendsto _).comp (hp j)) _ (hε n)] with r hr hr'
    exact ⟨hr,(dist_comm ..).trans_lt hr'⟩
  obtain ⟨J,hJ,hgood⟩ := slow_index hs
  have hlate (i k : ℕ → ℕ) (hi : Tendsto i atTop atTop) (hk : ∀ᶠ r in atTop, k r ≤ J (i r)) :
      Tendsto (fun r => a (i r) (k r)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp (hJ.comp hi))
    filter_upwards [hi.eventually hgood,hk] with r hr hkr
    exact (hr _ (Finset.mem_Iic.mpr hkr)).1
  refine ⟨J,hJ,hlate,fun i k hi hk Q hq => ?_⟩
  refine hc.lift hz hinj (hlate i k hi hk) (((hz.tendsto _).comp hq).congr_dist ?_)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (hεt.comp (hJ.comp hi))
  filter_upwards [hi.eventually hgood,hk] with r hr hkr
  exact (hr _ (Finset.mem_Iic.mpr hkr)).2.le

/-- Arbitrary moving levels on a common bounded range admit a further
subsequence with a limit in `F`. -/
def Approaches (V : ℕ → ℕ → X) (J : ℕ → ℕ) (F : Set X) : Prop :=
  ∀ i k : ℕ → ℕ, Tendsto i atTop atTop → Tendsto k atTop atTop →
    (∀ᶠ r in atTop, k r ≤ J (i r)) →
    ∃ Q ∈ F, ∃ v : ℕ → ℕ, StrictMono v ∧ Tendsto (fun r => V (i (v r)) (k (v r))) atTop (𝓝 Q)

theorem Track.approaches {F : Set X} (h : Track Y a P J)
    (hc : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∃ Q ∈ F, ∃ v : ℕ → ℕ, StrictMono v ∧ Tendsto (P ∘ k ∘ v) atTop (𝓝 Q)) :
    Approaches (fun i j => Y (a i j)) J F := by
  intro i k hi hk hj
  obtain ⟨Q,hQ,v,hv,hl⟩ := hc k hk
  have hs := hv.tendsto_atTop
  exact ⟨Q,hQ,v,hv,h.follow _ _ (hi.comp hs) (hs.eventually hj) _ hl⟩

/-- Keep any other finite-mesh constraints that hold for each fixed
offset pair, such as a prescribed initial part of the inner history. -/
theorem Track.select_both {b : ℕ → ℕ → ℝ} {V : ℕ → X} {W : ℕ → ℕ → Prop}
    {Q₁ Q₂ : X} (ha : Track Y a P J) (hb : Track Y b V J)
    (hJ : Tendsto J atTop atTop) (hp : Tendsto P atTop (𝓝 Q₁))
    (hv : Tendsto V atTop (𝓝 Q₂)) (hw : ∀ l, ∀ᶠ r in atTop, W l r) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ (∀ l, W l (i l)) ∧
      Tendsto (fun l => a (i l) l) atTop atTop ∧ Tendsto (fun l => b (i l) l) atTop atTop ∧
      Tendsto (fun l => Y (a (i l) l)) atTop (𝓝 Q₁) ∧
      Tendsto (fun l => Y (b (i l) l)) atTop (𝓝 Q₂) := by
  obtain ⟨v,hv',hs⟩ := extraction_forall_of_eventually fun l =>
    (hJ.eventually_ge_atTop l).and (hw l)
  have h := hv'.tendsto_atTop
  have hj : ∀ᶠ r in atTop, id r ≤ J (v r) := Eventually.of_forall fun r => (hs r).1
  exact ⟨v,hv',fun r => (hs r).2,ha.late v id h hj,hb.late v id h hj,
    ha.follow v id h hj _ hp,hb.follow v id h hj _ hv⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
