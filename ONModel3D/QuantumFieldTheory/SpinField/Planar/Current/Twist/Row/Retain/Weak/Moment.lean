module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Column
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Simultaneous interior time moments from finite-accuracy local comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak

open MeasureTheory NonGaussian
open NonGaussian.Relative
open NonGaussian.Relative.Weak (State)
open NonGaussian.Encounter NonGaussian.NearLeg NonGaussian.Threshold
open NonGaussian.Dipole.Label (Far)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J : State}
  {A Z : Finset Site} {δ ε : ℝ}
open NonGaussian.Relative.Weak (Spaced overhead shift shift_mem offset)

variable {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Site → Measure Ω}
  {ρ a : ℝ} {m n i l : ℕ} {o t w : Site}

def coefficient (s : Parameter ν ρ m n) := overhead m * (2*s.C) * (2*s.H)^m

theorem coefficient_pos (s : Parameter ν ρ m n) (hm : 0 < m) : 0 < coefficient s := by
  have hc := zero_lt_one.trans_le s.large
  have hh := s.positive
  have ho := Relative.Weak.overhead_pos hm
  unfold coefficient
  positivity

def admissible (s : Parameter ν ρ m n) (i : ℕ) (δ : ℝ) :=
  Budget ν ρ (s.Z * ((2:ℝ)^s.k)^3) i δ ∧
  Safe ν m (2^(i-s.k)) (2*s.H*NearLeg.width ν ρ i) δ

theorem allowable (hν : IsFreeBoundaryState betaChi ν) (s : Parameter ν ρ m n) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 - axial ν 1 ∧ ∀ i ≤ N, admissible s i δ := by
  have hs := s.columnPos
  have he := s.positive
  obtain ⟨ε,hε,hf⟩ := uniform N (admissible s) (by
    intro i
    obtain ⟨u,hu,hu'⟩ := budget hν ρ (by positivity : 0 < s.Z * ((2:ℝ)^s.k)^3) i
    have hw := width_pos hν ρ i
    obtain ⟨v,hv,hv'⟩ := safe hν m (2^(i-s.k)) (by positivity : 0 < 2*s.H*NearLeg.width ν ρ i)
    refine ⟨min u v,lt_min hu hv,fun {δ} hδ hl => ?_⟩
    exact ⟨hu' hδ (le_min_iff.mp hl).1,hv' hδ (le_min_iff.mp hl).2⟩)
  have hd := lt_min hε (sub_pos.mpr (axial_strict hν))
  exact ⟨_,hd,min_le_right ..,hf hd (min_le_left ..)⟩

theorem subscale {o' : Site} {j : ℕ} (hs : block o' j ⊆ block o i) : j ≤ i := by
  have hh := Finset.card_le_card hs
  rw [block,block,cube_card,cube_card,← pow_mul,← pow_mul] at hh
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  omega

def cost (s : Parameter ν ρ m n) (J : State) (w : Site) (a : ℝ) (o : Site) (i : ℕ)
    (x : Site) :=
  coefficient s * (width ν ρ i)^m * due J w a (duration ν ρ i) (block o i) x

theorem cost_nonneg (s : Parameter ν ρ m n) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 ≤ a) (hm : 0 < m) (x : Site) : 0 ≤ cost s J w a o i x :=
  mul_nonneg (mul_nonneg (coefficient_pos s hm).le (pow_nonneg (width_pos hν _ _).le _))
    (due_nonneg _ _ ha (duration_pos hν _ _).le _ _)

theorem separated (s : Parameter ν ρ m n) (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (g : Flow F μ J A w a) (h : Interior ν J A δ)
    (hm : Odd m) (ht : t ∈ A) (hi : i = n+(l+1)) (hl : s.k+2 ≤ l)
    (hb : block o i ⊆ A) (had : admissible s i δ) : Separated F (μ t) t (block o i) m (2^l) (cost s J w a o i) := by
  intro x hx hd he
  obtain ⟨u,hu⟩ := hm
  have hm' : 0 < m := by omega
  have hv := width_pos hν ρ i
  let r := 2^(i-s.k)
  let f := shift o r
  let V := 2*s.H * NearLeg.width ν ρ i
  let P := due J w a (duration ν ρ i) (block o i)
  have hP (z) : 0 ≤ P z := due_nonneg _ _ g.radius (duration_pos hν _ _).le _ _
  have hV : 0 < V := mul_pos (mul_pos zero_lt_two s.positive) hv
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
      (hleft _ hz) (ho _ (hleft _ hy)) hfar had.1
    have hs' : 2048 * s.Z * ((2:ℝ)^s.k)^3 ≤ 2*s.H := by linarith only [s.price]
    exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right hs' hv.le) (hsum z hz)
      (hP _) hV.le)
  have hhV : 72 * Qualification.amplitude ν (r/4) ≤ V := by
    refine (s.amp hν hρ (by omega : s.k+2 ≤ i)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left s.positive.le (by norm_num)) hv.le
  have hh := h.weak hν sp hlen hcount (fun z hz => hb (hx' _ hz)) ht
    (fun z hz => hb (ho _ (hleft _ hz))) (fun z _ => offset o r z) (s.drop r hr)
    s.strong s.large g.radius hhV
    (Finset.sum_nonneg (s := Finset.univ) (f := fun j => P (x j)) fun _ _ => hP _)
    (fun z hz => (pair_due J w g.radius (duration_pos hν ρ i) _ z).trans (hsum z hz)) hprice had.2
  refine hh.trans_eq ?_
  unfold V P
  simp only [cost,coefficient,← Finset.mul_sum,mul_pow]
  ring



variable [∀ t, IsFiniteMeasure (μ t)]

theorem rates (s : Parameter ν ρ m n)
    (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ)
    (g : Flow F μ J (block o i) w a) (h : Interior ν J (block o i) δ)
    (hm : Odd m) (hd : δ ≤ 1 - axial ν 1) (he : ∀ j ≤ i, admissible s j δ) :
    Rates ν ρ F μ (block o i) m n (s.k+2) (3*coefficient s) := by
  intro Z hZ hz t ht
  have hm' : 0 < m := by obtain ⟨u,hu⟩ := hm; omega
  refine ⟨fun _ _ => measureReal_nonneg,fun x hx =>
    (single g hν h.toStrong hd hx ht).trans
      (le_mul_of_one_le_left measureReal_nonneg hZ),?_⟩
  intro l hl b hb
  let v := n+(l+1)
  have hc := coefficient_pos s hm'
  have hv := width_pos hν ρ v
  refine ⟨cost s J w a b v,fun x _ => cost_nonneg s hν g.radius hm' x,
    separated s hν hρ g h hm ht rfl hl hb (he _ (subscale hb)),?_⟩
  simp only [cost,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (g.due_sum hν hz hZ hb)
    (by positivity : 0 ≤ coefficient s * (NearLeg.width ν ρ v)^m)).trans_eq ?_
  unfold mass v
  ring

theorem rates_at (s : Parameter ν ρ m n)
    (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ)
    (g : Flow F μ J A w a) (h : Interior ν J A δ)
    (hm : Odd m) (hd : δ ≤ 1 - axial ν 1) {N : ℕ} (he : ∀ j ≤ N, admissible s j δ)
    (hi : i ≤ N) (hb : block o i ⊆ A) :
    Rates ν ρ F μ (block o i) m n (s.k+2) (3*coefficient s) :=
  rates s hν hρ (restrict_flow g hb) (h.restrict hb) hm hd (fun j hj => he j (hj.trans hi))

/-- At any prescribed order one constant controls every scale.
Only the required precision of the local comparison varies with
the upper bound on the scale. -/
theorem moments (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Site → Measure Ω}
      [∀ t, IsFiniteMeasure (μ t)] {J A w a}, Flow F μ J A w a → Interior ν J A δ →
      ∀ {o i}, i ≤ N → block o i ⊆ A → row F μ (block o i) k ≤
        C * duration ν ρ i ^ k * mass μ (block o i) := by
  obtain ⟨m,hm,hm',hk,hg⟩ := exists_order hρ' k
  obtain ⟨n,hn,hn'⟩ := exists_stride (ρ := ρ) (m := m) (sub_pos.mpr hg)
  obtain ⟨s⟩ := parameter hν hρ hρ' m n
  obtain ⟨C,hC⟩ := exists_ratio hν hn' (s.k+2) (3*coefficient s)
  refine ⟨2*(4*C)^k,one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by linarith [hC.pos])),?_⟩
  intro N
  obtain ⟨δ,hδ,hd,he⟩ := allowable hν s N
  refine ⟨δ,hδ,?_⟩
  intro Ω _ F μ _ J A w a g h o i hi hb
  have hr := rates_at s hν hρ g h hm hd he hi hb
  have hh := hr.moments hν hρ' hC (by omega) hn (Finset.Subset.refl _) hk
  rw [mul_pow] at hh
  exact hh.trans_eq (by ring)

/-- A moment order above the three-dimensional cell count, uniformly
over the terminal point of the larger cell. -/
theorem grain (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ (m : ℕ) (C : ℝ), 2 ≤ m ∧ 3 < (3-ρ)*m ∧ 0 < C ∧
    ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Site → Measure Ω}
      [∀ t, IsFiniteMeasure (μ t)] {J o i w a}, i ≤ N →
      Flow F μ J (block o i) w a → Interior ν J (block o i) δ →
      ∀ {o' i'}, block o' i' ⊆ block o i → ∀ t ∈ block o i,
        F.power (μ t) (block o' i') m ≤
          C * Relative.scale ν ρ m i' * ∑ x ∈ block o' i', incoming μ x := by
  obtain ⟨m,hm,hm',_,hg⟩ := NearLeg.exists_order hρ' 3
  obtain ⟨n,hn,hn'⟩ := exists_stride (ρ := ρ) (m := m) (sub_pos.mpr hg)
  obtain ⟨s⟩ := parameter hν hρ hρ' m n
  obtain ⟨C,hC⟩ := exists_ratio hν hn' (s.k+2) (3*coefficient s)
  have hc := hC.pos
  refine ⟨m,C*(8*C),by omega,hg,by positivity,fun N => ?_⟩
  obtain ⟨δ,hδ,hd,he⟩ := allowable hν s N
  refine ⟨δ,hδ,?_⟩
  intro Ω _ F μ _ J o i w a hi g h o' i' hb t ht
  have hr := rates s hν hρ g h hm hd (fun j hj => he j (hj.trans hi))
  have hf := hr.first hν hρ' hC (by omega) hn
  exact (hr (8*C) (by linarith only [hc]) hf t ht).iterate hC (by omega) hn (by positivity) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak
end
