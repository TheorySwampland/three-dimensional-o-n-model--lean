module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Source

/-! Prepare the critical trials at every large separation using one
mass threshold. No positive heat dose has yet been used. The belt
needs only a positive power of the critical box sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform

open Critical Filter MeasureTheory Exclusion
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (boxDensity)
open Wall (Pair vacuum scale four)
open Wall.Separation (fieldMeasure map_original)
open Detection (Mixed)
open Delete (observe)
open Delete.Bond (Sample)
open Thermal.Ring (radius)
open scoped Topology

variable {ι : Type} {l : Filter ι} {N : ι → ℕ} {P : ι → Pair}
    {B K : ℕ} {v : Belt Sample B K} {C m ε : ℝ}

private theorem low (hs : v.spin = Prod.fst)
    (hv : ∀ n, v.law n = Delete.law K (radius B K n))
    (p : Pair) (n : ℕ) (D : Wall.Detector) (t : ℝ) :
    ((observe p B K n).original v n).real (D.low v.spin t n) =
      (fieldMeasure p).toMeasure.real (D.low id t n) := by
  have hm : (v.law n betaChi).toMeasure.map v.spin = vacuum := by
    rw [hs,hv,Delete.critical_law,Delete.Bond.map_spin]
  have he : MeasurableSet (D.low id t n) :=
    measurableSet_lt (D.continuous t n).measurable measurable_const
  rw [← show ((observe p B K n).original v n).map v.spin = (fieldMeasure p).toMeasure
      from map_original _ _ hm,map_measureReal_apply v.measurable he]
  rfl

theorem Test.detect (h : Test l N P m ε) (hs : v.spin = Prod.fst)
    (hv : ∀ n, v.law n = Delete.law K (radius B K n))
    (hC : 0 ≤ C) (he : 1/16 + ε + 4*C*ε ≤ 1/8) (e : Bool)
    (hf : ∀ᶠ i in l, (Detection.source (P i)).real
      (four Prod.fst ((observe (P i) B K (N i)).record e))ᶜ ≤ 1/16)
    (hr : ∀ᶠ i in l, ∀ D : Wall.Detector, ∀ k,
      (Detection.source (P i)).real (D.error Prod.fst ((observe (P i) B K (N i)).record e)
        (scale B K e) (N i) k) ≤ C * vacuum.real (D.high (scale B K e) (N i))) :
    Nonempty (Wall.Detection l v N (fun i => observe (P i) B K (N i)) m e) := by
  have hp : 0 < scale B K e := by
    cases e
    · exact Ring.inner_pos v.collar v.size
    · exact zero_lt_one
  obtain ⟨D,hD,hl,hh⟩ := h ⟨_,hp⟩
  refine ⟨⟨D,C,1/16,ε,ε,hC,he,hD,?_,?_,?_,?_⟩⟩
  · intro δ hδ
    filter_upwards [hf] with i hi
    rw [Detection.original_eq hs (congrFun (hv _) _),hs]
    exact hi.trans (le_add_of_nonneg_right hδ.le)
  · intro δ hδ
    filter_upwards [hl] with i hi
    rw [low hs hv]
    exact hi.le.trans (le_add_of_nonneg_right hδ.le)
  · intro δ hδ
    exact hh.mono fun _ hi => hi.le.trans (le_add_of_nonneg_right hδ.le)
  · intro δ hδ
    filter_upwards [hr] with i hi k
    rw [Detection.original_eq hs (congrFun (hv _) _),hs]
    exact (hi (D i) k).trans (le_add_of_nonneg_right hδ.le)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hS : IsRawField S} {p : RealTest} {I : Type} {d A α D : ℝ}
    {u : ℕ → ℕ} {j : ι → ℕ}

theorem regular (h : Transport.Control ν (11/4) C) (R : ℕ) :
    NonGaussian.Charge.Regular (boxSum ν) (1/4) C R := by
  intro r hr hR
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hR' : (0 : ℝ) < R := hr'.trans_le (Nat.cast_le.mpr hR)
  have hp := h.field r R hr hR
  have he : ((R:ℝ)/r)^(11/4:ℝ) = ((r:ℝ)/R)^(1/4:ℝ) / ((r:ℝ)/R)^3 := by
    rw [show (R:ℝ)/r = ((r:ℝ)/R)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity),← Real.rpow_natCast,← Real.rpow_sub (by positivity)]
    norm_num
  rw [Transport.mark_rpow hr hR,boxDensity,boxDensity,div_le_iff₀ (by positivity),he] at hp
  refine hp.trans_eq ?_
  rw [div_pow]
  field_simp

theorem belt (h : Bond.Recovers ν hS p) (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ≠ 0) (ht : Current.BoundedTwist) (hB : 8 < B) (hK : 256 ≤ K) :
    ∃ v : Belt Sample B K, v.spin = Prod.fst ∧ ∀ n, v.law n = Delete.law K (radius B K n) := by
  obtain ⟨C,hC⟩ := h.control hν hp ht
  rw [StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi] at hC
  exact ⟨Delete.belt hB hK (by norm_num : (0:ℝ) < 1/4) (regular hC) ht,rfl,fun _ => rfl⟩

theorem prepare [l.NeBot] (F : Family l (u ∘ j) P I)
    (hb : Bond.Recovers ν hS p) (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ≠ 0) (ht : Current.BoundedTwist) (hu : Tendsto u atTop atTop)
    (hj : Tendsto j l atTop) (h : Marks l (u ∘ j) P d A)
    (hd : 0 < d) (hd' : d ≤ 3) (hα : d < α) (hg : Detection.Decay l (u ∘ j) P α d D) :
    Fourth.Sources u d := by
  obtain ⟨R,hR,hfour⟩ := Detection.four_bound (l := l) ht hd' (sq_nonneg A)
  obtain ⟨G,hG,hgap⟩ := Detection.gaps ht (hd.trans hα).le hα A D
  let B := max 9 (4 * Detection.width R G 24)
  have hB : 8 < B := lt_of_lt_of_le (by decide : 8 < 9) (le_max_left ..)
  have hw : 4 * Detection.width R G 24 ≤ B := le_max_right ..
  have hn := hu.comp hj
  obtain ⟨H,hH,hr⟩ := reset (l := l) (N := u ∘ j) ht d h.bounds.positive hB
  obtain ⟨C,hc⟩ := cover (l := l) (N := u ∘ j) ht A d hB
  let ε : ℝ := (1/16) / (1 + 4*H)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε < 1 := (div_lt_iff₀ (by positivity : 0 < 1 + 4*H)).mpr (by linarith)
  have he' : 1/16 + ε + 4*H*ε ≤ 1/8 := by
    have hh : ε * (1 + 4 * H) = 1/16 := div_mul_cancel₀ _ (by positivity)
    linarith only [hh]
  obtain ⟨m,hm,htest⟩ := F.test hε he
  obtain ⟨_,_,hcut⟩ := Delete.Cover.single_eventual ht C
  refine ⟨B,hB,m,hm,C,Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop 256] with K hK
  obtain ⟨v,hs,hv⟩ := belt hb hν hp ht hB hK
  obtain ⟨Q,hx,hy,hpos⟩ := h.bounds.place hn hB hK
  have h' := h.replace hx hy
  have heq (i) : (Q i).source = (P i).source := by
    funext σ
    rw [Pair.source,Pair.source,hx,hy]
  have hcover := hc hK h'.bounds hn hpos
  have hsingle := hcut v hs (fun n b => congrFun (hv n) b) l (u ∘ j) Q m d hn hpos hcover
  refine ⟨v,ι,l,j,Q,inferInstance,hj,
    ⟨hn,hs,hv,hpos,hpos.mono fun i hi => Delete.frame_local hs hi _ m,h'.normalize,?_⟩,
      hcover,h'.mean⟩
  intro e
  refine (htest.replace heq).detect hs hv hH.le he' e ?_ (hr hK h'.bounds hn hpos e)
  have hmixed := hgap (by omega : 4 ≤ R) hB hK h.bounds hn h.normalize hg e
  have hprep := h'.bounds.prepared hn hB hK (by omega : 4 ≤ R) (by omega : 1 ≤ G) e
  refine hfour le_rfl (by omega : 1 ≤ G) hw hs (fun n => congrFun (hv n) _) hn hpos
    hsingle h'.mean h'.normalize hprep (h'.balanced B K R G e) ?_
  simpa only [Mixed,Detection.source,Pair.original,heq] using hmixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform
end
