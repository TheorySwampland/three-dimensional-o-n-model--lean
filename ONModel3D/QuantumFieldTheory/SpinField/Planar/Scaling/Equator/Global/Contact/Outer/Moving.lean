module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Moving.Shift

/-! Comparison of two moving resolvents. A fixed right translation leaves room for a countable set of tests between the two arguments. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open MeasureTheory Set

open Filter UniqueCFT.Entropy.Kosaki TopologicalSpace
open scoped Topology

theorem moving {ι : Type*} {l : Filter ι} {F G : ι → ℝ → ℝ} {d : ℝ → ℝ} {ε : ℝ}
    (hf : ∀ i, IntegrableOn (integrand (F i)) (Ioi 0))
    (ha : ∀ i, AntitoneOn (F i) (Ioi 0))
    (hg : ∀ i, IntegrableOn (integrand (G i)) (Ioi 0))
    (hb : ∀ i, AntitoneOn (G i) (Ioi 0))
    (hpos : ∀ i t, 0 < t → 0 ≤ integrand (G i) t)
    (hd : IntegrableOn d (Ioi 0))
    (hs : ∀ᶠ i in l, ∀ t : ℝ, 0 < t → integrand (F i) t ≤ d t)
    (h : ∀ t : ℝ, 0 < t → ∀ η : ℝ, 0 < η → ∀ᶠ i in l, F i t ≤ G i t + η)
    (hε : 0 < ε) : ∀ᶠ i in l, entropyIntegral (F i) ≤ entropyIntegral (G i) + ε := by
  by_contra hn
  have hbad := not_eventually.mp hn
  let z := denseSeq ℝ
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsel (n : ℕ) : ∃ i, (¬ entropyIntegral (F i) ≤ entropyIntegral (G i) + ε) ∧
      (∀ t : ℝ, 0 < t → integrand (F i) t ≤ d t) ∧
      ∀ j ∈ Finset.range n, 0 < z j → F i (z j) ≤ G i (z j) + δ n := by
    apply Frequently.exists
    refine hbad.and_eventually (hs.and ((eventually_all_finset _).mpr ?_))
    intro j _
    by_cases hj : 0 < z j
    · exact (h _ hj _ (hp n)).mono fun _ hu _ => hu
    exact .of_forall fun _ h₀ => False.elim (hj h₀)
  choose v hv hw he using hsel
  obtain ⟨a,ha',hc⟩ := Moving.narrow hd (half_pos hε)
  let P (n : ℕ) (t : ℝ) := integrand (F (v n)) (t+a) - integrand (G (v n)) t
  have hfit (n : ℕ) : IntegrableOn (P n) (Ioi 0) :=
    (Moving.shift ha' (hf (v n))).1.sub (hg (v n))
  have hdom (n : ℕ) (t : ℝ) (ht' : 0 < t) : P n t ≤ d (t+a) :=
    (sub_le_self _ (hpos _ t ht')).trans (hw n _ (add_pos ht' ha'))
  have hpt (t : ℝ) (ht' : 0 < t) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in atTop, P n t < a * envelope 1 t + η := by
    obtain ⟨j,hj⟩ := (denseRange_denseSeq ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (lt_add_of_pos_right t ha'))
    change z j ∈ Ioo t (t+a) at hj
    have hz : 0 < z j := ht'.trans hj.1
    filter_upwards [eventually_gt_atTop j,ht.eventually_lt_const hη] with n hn hn'
    have h₁ := ha (v n) hz (add_pos ht' ha') hj.2.le
    have h₂ := hb (v n) ht' hz hj.1.le
    unfold P integrand
    linarith only [Moving.baseline ht' ha',h₁,h₂,he n j (Finset.mem_range.mpr hn) hz,hn']
  obtain ⟨n,hn⟩ := (eventually_integral_le hfit ((integrableOn_envelope 1).const_mul a)
    (Moving.shift ha' hd).1 hdom hpt (half_pos hε)).exists
  change (∫ t in Ioi 0, integrand (F (v n)) (t+a) - integrand (G (v n)) t) ≤
    (∫ t in Ioi 0, a * envelope 1 t) + ε/2 at hn
  rw [integral_sub (Moving.shift ha' (hf (v n))).1 (hg (v n)),integral_const_mul] at hn
  have hh := setIntegral_mono_on (s := Ioc 0 a) ((hf (v n)).mono_set Ioc_subset_Ioi_self)
    (hd.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc (fun t ht => hw n t ht.1)
  apply hv n
  unfold entropyIntegral
  rw [(Moving.shift ha' (hf (v n))).2]
  linarith only [hh,hc,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
