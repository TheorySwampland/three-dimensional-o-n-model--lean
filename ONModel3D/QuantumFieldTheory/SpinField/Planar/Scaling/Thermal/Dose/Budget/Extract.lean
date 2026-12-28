module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Widen

/-! The thermal dimension and the allowed slack are determined in
that order. The slack is selected after the physical space and both
test vectors have been obtained. No comparison of spectral gaps at
different magnetic laws is involved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget

open Critical Filter MeasureTheory NonGaussian Stress.Fixed
open Mirror (Packet Reads)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {s : Set ℝ} {d A δ e : ℝ}
  {n r w : ℕ → ℕ} {X : ℕ → Observable}

private theorem multiply (h : Packet ν d n r X) (ha : 0 < A) :
    Packet ν d n r (fun i => A • X i) := by
  obtain ⟨B,hB,hg⟩ := h.growth
  refine ⟨h.strict,h.start,h.positive,fun i => Mirror.scale (h.test i) _,
    h.small,A*B,mul_pos ha hB,?_⟩
  intro v hv hv'
  filter_upwards [hg v hv hv'] with i hi
  rw [prediction_smul,abs_of_pos ha,mul_assoc]
  exact mul_le_mul_of_nonneg_left hi ha.le

theorem packets (h : ∀ i, Witness ν δ (i+1) (r i) (n i) (X i))
    (hw : StrictMono w) (hn : StrictMono (n ∘ w)) (hs : Unit.Scale ν (n ∘ w) e) :
    ∀ α > (0:ℝ), Packet ν (e+α) (n ∘ w) (r ∘ w) (X ∘ w) := by
  intro α ha
  obtain ⟨C,hC,hp⟩ := weight_power (Real.one_lt_rpow one_lt_two ha)
  let D := C * (2:ℝ)^α
  have hD : 0 < D := by unfold D; positivity
  have ht : ∀ i, Mirror.Witness ν α (δ/D) (i+1) (r i) (n i) (D⁻¹ • X i) :=
    fun i => (h i).power ha hC hp
  have hx := Mirror.packet (Mirror.thin ht hw) hn hs
  simpa only [Function.comp_def,smul_smul,mul_inv_cancel₀ hD.ne',one_smul] using multiply hx hD

theorem eliminates (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s)
    (he : ∀ e ∈ s, e < 11/4) (ht : Current.BoundedTwist)
    (hc : Reads ν S f s 1 0) : Eliminates ν := by
  by_contra h
  obtain ⟨k,C,U,L,hb⟩ := Scalar.bound hν hS hf hs he ht
  obtain ⟨δ,hδ,hbad⟩ := failure hν hb h
  choose r n X h using hbad
  have hp (i) : i+1 ≤ n i := (Nat.le_mul_of_pos_right _ (by
    have := (h i).start
    omega)).trans (h i).large
  obtain ⟨u,hu,hn⟩ := strictMono_subseq_of_id_le (u := n)
    (fun i => (Nat.le_succ _).trans (hp i))
  have hp' (i) : 0 < (n ∘ u) i := (Nat.succ_pos _).trans_le (hp _)
  obtain ⟨v,Q,hv,hQ,_⟩ := probe_extract hν hS hf (vanishing_reciprocal hn hp')
  obtain ⟨e,he',hscale⟩ := hs _ (fun i => hp' (v i)) Q (hn.comp hv) hQ
  have hx := packets h (hu.comp hv) (hn.comp hv) hscale
  have hy := (hx 1 one_pos).reference hν one_pos hb hscale
  obtain ⟨w,hw,I,hg⟩ := hc _ (fun i => hp' (v i)) Q e (hn.comp hv) hQ he' hscale
    _ _ _ (hx 1 one_pos) hy
  rw [add_zero] at hg
  obtain ⟨α,ha,hg'⟩ := hg.widen
  have hx' := hx α ha
  have hy' := hx'.reference hν ha hb hscale
  exact I.contradiction (e := e) hν ht hg' (hx'.reindex hw) (hy'.reindex hw)
    (fun t ht' => (hscale t ht').comp hw.tendsto_atTop)
    (fun i => (h (u (v (w i)))).null) hδ (fun i => (h (u (v (w i)))).lower)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget
end
