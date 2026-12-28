module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Mean

/-! Control all labels on a fixed compact set at once. Any failure
of the bound would give a converging moving label on a subsequence
of the original realizing column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Critical NonGaussian
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {I : Set ℝ} {G : ℝ → ℝ → ℝ} {g : FieldLaw 2 → ℝ → ℝ}
    {t : ℕ → ℝ} {P : FieldLaw 2} {T : ℝ}

def target (p : RealTest) (g : FieldLaw 2 → ℝ → ℝ) (P : FieldLaw 2) (z : ℝ × ℝ) :=
  g (Orbit.timeAct p z.1 P) z.2

theorem Tracks.moving (h : Tracks ν S p I G g) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun j => Scaling.law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 P))
    {u : ℕ → ℝ × ℝ} {z : ℝ × ℝ} (hz : z.2 ∈ I) (hu : Tendsto u atTop (𝓝 z))
    (hi : ∀ i, (u i).2 ∈ I) :
    Tendsto (fun j => G (inner (t j) (u j)) (scale (t j) (u j))) atTop (𝓝 (target p g P z)) := by
  have hm := Orbit.tendsto_timeAct hν hS hp ht hl hu.fst_nhds
  have ht' : Tendsto (fun j => t j + (u j).1) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (z.1-1) ht)
    filter_upwards [hu.fst_nhds.eventually_const_le (sub_one_lt _)] with j hj
    exact add_le_add_right hj _
  exact h _ _ ht' hm _ hz _ (tendsto_nhdsWithin_iff.mpr ⟨hu.snd_nhds,.of_forall hi⟩)

theorem Tracks.bounded (h : Tracks ν S p I G g) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hc : IsCompact I)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun j => Scaling.law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 P))
    (T : ℝ) :
    ∃ D : ℝ, ∀ᶠ j in atTop, ∀ z ∈ Icc 0 T ×ˢ I,
      ‖G (inner (t j) z) (scale (t j) z)‖ ≤ D := by
  by_contra hn
  have he (n : ℕ) : ∃ j ≥ n, ∃ z ∈ Icc 0 T ×ˢ I,
      (n:ℝ) < ‖G (inner (t j) z) (scale (t j) z)‖ := by
    by_contra! hb
    exact hn ⟨n,eventually_atTop.mpr ⟨n,hb⟩⟩
  choose k hk u hu hbad using he
  obtain ⟨z,hz,i,hi,hz'⟩ := (isCompact_Icc.prod hc).tendsto_subseq hu
  have hk' := (tendsto_atTop_mono hk tendsto_id).comp hi.tendsto_atTop
  have hb := h.moving hν hS hp (ht.comp hk') (hl.comp hk') hz.2 hz'
    (fun j => (hu (i j)).2)
  obtain ⟨j,h₁,h₂⟩ := ((hb.norm.eventually_le_const (lt_add_one _)).and
    ((tendsto_natCast_atTop_atTop.comp hi.tendsto_atTop).eventually_ge_atTop
      (‖target p g P z‖ + 1))).exists
  exact (hbad (i j)).not_ge (h₁.trans h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
