module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Parameter

/-! Charge an odd separated tuple to its individual label prices
using the actual incoming correlation and cell occupation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Encounter NearLeg Threshold
open Charge.Tail (radius radius_sub radius_le)
open Dipole.Label (Far)

open Weak

variable {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Site → Measure Ω}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ a : ℝ} {m n i l : ℕ}
  {J : State} {A : Finset Site} {o t w : Site}

def cost (s : Parameter ν ρ m n) (J : State) (w : Site) (a : ℝ) (o : Site) (i : ℕ)
    (x : Site) :=
  s.coefficient * (width ν ρ i)^m * due J w a (duration ν ρ i) (block o i) x

theorem cost_nonneg (s : Parameter ν ρ m n) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 ≤ a) (hm : 0 < m) (x : Site) : 0 ≤ cost s J w a o i x :=
  mul_nonneg (mul_nonneg (s.coefficient_pos hm).le (pow_nonneg (width_pos hν _ _).le _))
    (due_nonneg _ _ ha (duration_pos hν _ _).le _ _)

theorem Parameter.separated (s : Parameter ν ρ m n) (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (g : Flow F μ J A w a) (h : Interior ν J A)
    (hm : Odd m) (ht : t ∈ A) (hi : i = n+(l+1)) (hl : s.k+2 ≤ l)
    (hb : block o i ⊆ A) : Separated F (μ t) t (block o i) m (2^l) (cost s J w a o i) := by
  intro x hx hd he
  obtain ⟨u,hu⟩ := hm
  have hm' : 0 < m := by omega
  have hv := width_pos hν ρ i
  let r := 2^(i-s.k)
  let f := shift o r
  let V := s.H * NearLeg.width ν ρ i
  let P := due J w a (duration ν ρ i) (block o i)
  have hP (z) : 0 ≤ P z := due_nonneg _ _ g.radius (duration_pos hν _ _).le _ _
  have hV : 0 < V := mul_pos s.positive hv
  have hr : 0 < r := by unfold r; positivity
  have hsr : s.D*r + 2*r ≤ 2^l := s.inside hi hl
  have hsr' : 2*r ≤ 2^l := by omega
  have hs : 2*r ≤ 2^i := hsr'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ho (z) (hz : z ∈ block o i) : f z ∈ block o i := shift_mem hs hz
  refine g.odd t ht ⟨u,hu⟩ x (fun j => hb (hx j)) _
    (Finset.sum_nonneg fun _ _ => cost_nonneg _ hν g.radius hm' _) ?_
  intro X Y hXY hcount
  have hmem (z) (hz : z ∈ X++Y) := List.mem_ofFn.mp (hXY.mem_iff.mpr hz)
  have hx' (z) (hz : z ∈ X++Y) : z ∈ block o i := by
    obtain ⟨j,rfl⟩ := hmem _ hz
    exact hx j
  have hleft (z) (hz : z ∈ X) := hx' _ (List.mem_append_left Y hz)
  have sp : Spaced (X++Y) t (s.D*r) r := by
    refine ⟨hr,Nat.le_mul_of_pos_left _ s.pos,?_,?_⟩
    · exact hXY.pairwise (List.pairwise_ofFn.mpr fun j k hj =>
        (show Far (2^l) (x j) (x k) from hd hj.ne).mono hsr) (fun h => h.symm)
    intro z hz
    obtain ⟨j,rfl⟩ := hmem _ hz
    exact (show Far (2^l) (x j) t from he j).symm.mono hsr'
  have hlen : X.length+Y.length = m := by
    simpa only [List.length_append,List.length_ofFn] using hXY.length_eq.symm
  have hsum (z) (hz : z ∈ X) : P z ≤ ∑ j, P (x j) := by
    obtain ⟨j,rfl⟩ := hmem _ (List.mem_append_left Y hz)
    exact Finset.single_le_sum (f := fun k => P (x k)) (fun _ _ => hP _) (Finset.mem_univ j)
  have hprice (z) (hz : z ∈ X) (y) (hy : y ∈ X) :
      a * J.visit z w (f y) ≤ V * ∑ j, P (x j) := by
    have hfar : (2:ℝ)^(i-s.k) ≤ dist (f y) z := by
      have hr' := sp.inward (List.mem_append_left Y hy)
        (List.mem_append_left Y hz) (offset o r y)
      simpa only [Far,r,Nat.cast_pow,Nat.cast_two] using hr'
    have hh := visit_due hν s.column s.columnPos.le h hb g.radius w
      (hleft _ hz) (ho _ (hleft _ hy)) hfar
    exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right s.price hv.le) (hsum z hz)
      (hP _) hV.le)
  have hh := h.weak hν sp hlen hcount (fun z hz => hb (hx' _ hz)) ht
    (fun z hz => hb (ho _ (hleft _ hz))) (fun z _ => offset o r z) (s.drop r hr)
    s.strong s.large g.radius (s.amp hν hρ (by omega : s.k+2 ≤ i))
    (Finset.sum_nonneg (s := Finset.univ) (f := fun j => P (x j)) fun _ _ => hP _)
    (fun z hz => (pair_due J w g.radius (duration_pos hν ρ i) _ z).trans (hsum z hz)) hprice
  refine hh.trans_eq ?_
  simp only [cost,Parameter.coefficient,← Finset.mul_sum,mul_pow]
  unfold P
  ring

variable [∀ t, IsFiniteMeasure (μ t)]

theorem Parameter.rates (s : Parameter ν ρ m n)
    (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ)
    (g : Flow F μ J A w a) (h : Interior ν J A) (hm : Odd m) :
    Rates ν ρ F μ A m n (s.k+2) (3*s.coefficient) := by
  intro Z hZ hz t ht
  have hm' : 0 < m := by obtain ⟨u,hu⟩ := hm; omega
  refine ⟨fun _ _ => measureReal_nonneg,fun x hx => (g.one_le h hx ht).trans
    (le_mul_of_one_le_left measureReal_nonneg hZ),?_⟩
  intro l hl b hb
  let v := n+(l+1)
  have hc := s.coefficient_pos hm'
  have hv := width_pos hν ρ v
  refine ⟨cost s J w a b v,fun x _ => cost_nonneg s hν g.radius hm' x,
    s.separated hν hρ g h hm ht rfl hl hb,?_⟩
  simp only [cost,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (g.due_sum hν hz hZ hb)
    (by positivity : 0 ≤ s.coefficient * (NearLeg.width ν ρ v)^m)).trans_eq ?_
  unfold mass v
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
