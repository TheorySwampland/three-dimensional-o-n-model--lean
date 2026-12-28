module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Bases

/-! Pass from a scaling dimension at each magnetic cluster law to
uniform powers on the tail. The extremal thermal doubling ratios are
attained along (possibly different) magnetic subsequences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology

/-- The two-point part of the thermal scaling statement along every
realization of a magnetic cluster law. No common exponent is required. -/
def OnClusters (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (f : RealTest) (s : Set ℝ) : Prop :=
  ∀ (u : ℕ → ℕ) (hup : ∀ i, 0 < u i) (Q : FieldLaw 2), StrictMono u →
    HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q →
    ∃ e ∈ s, Scale ν u e

def doubling (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) : ℝ :=
  p ν (2*n) / p ν n

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {s : Set ℝ} {u : ℕ → ℕ} {Q : FieldLaw 2}

theorem OnClusters.ratio (h : OnClusters ν S f s) (hu : StrictMono u)
    {hup : ∀ i, 0 < u i} (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q) :
    ∃ e ∈ s, Ratio (T ν) u (3 - e) := by
  obtain ⟨e,he,hs⟩ := h u hup Q hu hc
  exact ⟨e,he,Unit.ratio hu.tendsto_atTop hs⟩

theorem OnClusters.read_doubling (h : OnClusters ν S f s)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    {c : ℝ} (hc : MapClusterPt c atTop (doubling ν)) : ∃ e ∈ s, c = 2 ^ (-e) := by
  obtain ⟨v,hv,ht⟩ := hc.tendsto_subseq
  have hshift : StrictMono (fun n : ℕ => n + 1) := strictMono_id.add_const 1
  have hp (i : ℕ) : 0 < v (i + 1) := Nat.zero_lt_of_lt (hv (Nat.succ_pos i))
  have ha := vanishing_reciprocal (hv.comp hshift) hp
  obtain ⟨k,Q,hk,hl,_⟩ := probe_extract hν hS hf ha
  obtain ⟨e,he,he'⟩ := h _ (fun i => hp (k i)) Q ((hv.comp hshift).comp hk) hl
  refine ⟨e,he,tendsto_nhds_unique (ht.comp (hshift.comp hk).tendsto_atTop) ?_⟩
  refine (he' 2 zero_lt_two).congr fun i => ?_
  simp only [Function.comp_apply, doubling, ← Nat.cast_two (R := ℝ), ← Nat.cast_mul,
    Nat.floor_natCast]

theorem doubling_bounded (hν : IsFreeBoundaryState betaChi ν) :
    IsBoundedUnder (· ≥ ·) atTop (doubling ν) ∧ IsBoundedUnder (· ≤ ·) atTop (doubling ν) := by
  refine ⟨isBoundedUnder_of_eventually_ge (a := 0) (.of_forall fun n =>
      div_nonneg (p_nonneg ν _) (p_nonneg ν _)),
    isBoundedUnder_of_eventually_le (a := 1) (.of_forall fun n => ?_)⟩
  exact (div_le_one (p_pos hν n)).mpr (p_antitone hν (by omega))

/-- The worst limiting doubling ratio is still strictly better than the
endpoint power. This uses compactness before selecting the exponent. -/
theorem OnClusters.lower_step (h : OnClusters ν S f s)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hs : ∀ e ∈ s, e < 11/4) :
    ∃ d : ℝ, 1 < d ∧ d < 11/4 ∧ ∀ᶠ n in atTop, 2 ^ (-d) * p ν n ≤ p ν (2*n) := by
  obtain ⟨hl,hu⟩ := doubling_bounded hν
  obtain ⟨e,he,he'⟩ := h.read_doubling hν hS hf
    (isLeast_mapClusterPt_liminf hu.isCoboundedUnder_ge hl).1
  obtain ⟨d,hd,hd'⟩ := exists_between (max_lt (by norm_num : (1 : ℝ) < 11/4) (hs e he))
  have hc : (2 : ℝ) ^ (-d) < liminf (doubling ν) atTop := by
    rw [he']
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg (max_lt_iff.mp hd).2)
  refine ⟨d,(max_lt_iff.mp hd).1,hd',?_⟩
  exact (eventually_lt_of_lt_liminf hc hl).mono fun n hn =>
    (le_div_iff₀ (p_pos hν n)).mp hn.le

/-- The complementary estimate uses the lower edge of the possible
thermal dimensions. -/
theorem OnClusters.upper_step (h : OnClusters ν S f s)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hs : ∀ e ∈ s, 1 < e) :
    ∃ d : ℝ, 1 < d ∧ ∀ᶠ n in atTop, p ν (2*n) ≤ 2 ^ (-d) * p ν n := by
  obtain ⟨hl,hu⟩ := doubling_bounded hν
  obtain ⟨e,he,he'⟩ := h.read_doubling hν hS hf
    (isGreatest_mapClusterPt_limsup hl.isCoboundedUnder_le hu).1
  obtain ⟨d,hd,hd'⟩ := exists_between (hs e he)
  have hc : limsup (doubling ν) atTop < (2 : ℝ) ^ (-d) := by
    rw [he']
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg hd')
  exact ⟨d,hd,(eventually_lt_of_limsup_lt hc hu).mono fun n hn =>
    (div_le_iff₀ (p_pos hν n)).mp hn.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
end
