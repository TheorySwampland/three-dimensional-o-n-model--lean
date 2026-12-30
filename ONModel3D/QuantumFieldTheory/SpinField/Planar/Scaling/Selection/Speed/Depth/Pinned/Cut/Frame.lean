module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Cut.Stretch
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The faces of a box and a sheet of spins across its middle. The
information between the sheet and the faces has a small second lateral
difference: near the ends of the box it is the same for boxes of different
lateral size, and in the middle only the distant time faces remain. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {s : ℕ} {t : Fin 3} {a b τ : ℤ} {x : Site}

/-- Lattice point with time a and lateral coordinates p, q. -/
@[expose] def site (t : Fin 3) (a p q : ℤ) : Site := Pi.single t a + Pi.single (t+1) p + Pi.single (t+2) q

theorem site_time (t : Fin 3) (a p q : ℤ) : site t a p q t = a := by fin_cases t <;> simp [site]
theorem site_first (t : Fin 3) (a p q : ℤ) : site t a p q (t+1) = p := by fin_cases t <;> simp [site]
theorem site_second (t : Fin 3) (a p q : ℤ) : site t a p q (t+2) = q := by fin_cases t <;> simp [site]

private theorem axis_cases : ∀ i t : Fin 3, i = t ∨ i = t+1 ∨ i = t+2 := by decide

theorem forall_axis (t : Fin 3) {p : Fin 3 → Prop} : (∀ i, p i) ↔ p t ∧ p (t+1) ∧ p (t+2) := by
  refine ⟨fun h => ⟨h _,h _,h _⟩,fun ⟨h₀,h₁,h₂⟩ i => ?_⟩
  rcases axis_cases i t with rfl | rfl | rfl
  exacts [h₀,h₁,h₂]

@[expose] def tile (t : Fin 3) (a p q a' p' q' : ℤ) : Finset Site :=
  Stress.Fixed.Construction.Displacement.Report.Layer.rect (site t a p q,site t a' p' q')

theorem mem_tile {p q a' p' q' : ℤ} : x ∈ tile t a p q a' p' q' ↔
    (a ≤ x t ∧ x t ≤ a') ∧ (p ≤ x (t+1) ∧ x (t+1) ≤ p') ∧ (q ≤ x (t+2) ∧ x (t+2) ≤ q') := by
  rw [tile,mem_rect,forall_axis t]
  simp only [site_time,site_first,site_second]

theorem boxes_tile (t : Fin 3) (a p q a' p' q' : ℤ) : Boxes 1 (tile t a p q a' p' q') :=
  ⟨{(site t a p q,site t a' p' q')},(card_singleton _).le,singleton_biUnion.symm⟩

/-- Lateral width s or 2s. -/
@[expose] def extent (s : ℕ) (b : Bool) : ℤ := if b then 2*s else s

/-- All six faces of the box with times from a to b. -/
@[expose] def wall (t : Fin 3) (s : ℕ) (a b : ℤ) (u v : Bool) : Finset Site :=
  tile t a 0 0 a (extent s u) (extent s v) ∪ tile t b 0 0 b (extent s u) (extent s v) ∪
    (tile t a 0 0 b 0 (extent s v) ∪ tile t a (extent s u) 0 b (extent s u) (extent s v)) ∪
    (tile t a 0 0 b (extent s u) 0 ∪ tile t a 0 (extent s v) b (extent s u) (extent s v))

/-- The spins strictly inside at time τ. -/
@[expose] def sheet (t : Fin 3) (s : ℕ) (τ : ℤ) (u v : Bool) : Finset Site :=
  tile t τ 1 1 τ (extent s u-1) (extent s v-1)

theorem boxes_wall (t : Fin 3) (s : ℕ) (a b : ℤ) (u v : Bool) : Boxes 6 (wall t s a b u v) :=
  (((boxes_tile ..).union (boxes_tile ..)).union ((boxes_tile ..).union (boxes_tile ..))).union
    ((boxes_tile ..).union (boxes_tile ..))

theorem extent_pos (hs : 1 ≤ s) (b : Bool) : (s:ℤ) ≤ extent s b ∧ extent s b ≤ 2*s := by
  unfold extent
  split <;> omega

theorem mem_wall (hab : a ≤ b) (u v : Bool) : x ∈ wall t s a b u v ↔
    (a ≤ x t ∧ x t ≤ b) ∧ (0 ≤ x (t+1) ∧ x (t+1) ≤ extent s u) ∧ (0 ≤ x (t+2) ∧ x (t+2) ≤ extent s v) ∧
      (x t = a ∨ x t = b ∨ x (t+1) = 0 ∨ x (t+1) = extent s u ∨ x (t+2) = 0 ∨ x (t+2) = extent s v) := by
  have h₁ : 0 ≤ extent s u := by unfold extent; split <;> positivity
  have h₂ : 0 ≤ extent s v := by unfold extent; split <;> positivity
  simp only [wall,mem_union,mem_tile]
  omega

theorem mem_sheet (u v : Bool) : x ∈ sheet t s τ u v ↔
    x t = τ ∧ (0 < x (t+1) ∧ x (t+1) < extent s u) ∧ (0 < x (t+2) ∧ x (t+2) < extent s v) := by
  simp only [sheet,mem_tile]
  omega

private theorem small_const (ν : ProbabilityMeasure Ω) (t : Fin 3) (s : ℕ) : Small ν t s 0 (loglaw ν ∅) := by
  have h : centre ν (loglaw ν ∅) = (0:ℝ) • centre ν (loglaw ν ∅) := by
    ext σ
    have hc (τ : Ω) : loglaw ν ∅ τ = loglaw ν ∅ σ := loglaw_reads ν ∅ fun x hx => absurd hx (by simp)
    rw [zero_smul,centre_apply]
    simp only [hc]
    rw [integral_const,probReal_univ,one_smul,sub_self,ContinuousMap.zero_apply]
  refine .of_forall fun n => ?_
  rw [h,lateral_smul,size_smul,abs_zero,zero_mul]

/-- A sheet and two distant time faces. -/
theorem middle_small (hν : IsFreeBoundaryState betaChi ν) {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ (Z P : Finset Site) (t : Fin 3) (a b τ : ℤ), Boxes 100 Z → Boxes 100 P →
      Z ⊆ box (M*s) → P ⊆ box (M*s) → (∀ x ∈ P, x t = τ) → (∀ x ∈ Z, x t = a ∨ x t = b) → a+s ≤ τ → τ+s ≤ b →
      Small ν t s C (loglaw ν (Z ∪ P) - loglaw ν Z - loglaw ν P) := by
  obtain ⟨C,hC,h⟩ := slit_small hν hM
  refine ⟨C+C+C+0,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 8] with s hs hs₁ Z P t a b τ h₁ h₂ h₃ h₄ hP hZ ha hb
  let c := τ+1
  let d := τ+s-1
  let Q := Z ∪ P
  have hQ : Q ⊆ box (M*s) := union_subset h₃ h₄
  have p₁ := hs Q t c d (h₁.union h₂) hQ (by omega) t
  have p₂ := hs (low t d Q) t (a+1) (τ-1) ((h₁.union h₂).low t d) ((low_subset ..).trans hQ) (by omega) t
  have p₃ := hs Z t c d (h₁.mono (by norm_num)) h₃ (by omega) t
  have e₂ : low t d (high t c Z) = ∅ := by
    ext x
    simp only [mem_low,mem_high,notMem_empty,iff_false]
    rintro ⟨⟨hx,h₅⟩,h₆⟩
    have := hZ x hx
    omega
  have e₃ : low t (τ-1) P = ∅ := by
    ext x
    simp only [mem_low,notMem_empty,iff_false]
    rintro ⟨hx,h₅⟩
    have := hP x hx
    omega
  have e₄ : high t (a+1) (low t d Q) = P := by
    ext x
    simp only [mem_low,mem_high,Q,mem_union]
    constructor
    · rintro ⟨⟨hx | hx,h₇⟩,h₅⟩
      · have := hZ x hx; omega
      · exact hx
    · intro hx
      have := hP x hx
      exact ⟨⟨.inr hx,by omega⟩,by omega⟩
  have e₅ : low t (τ-1) (low t d Q) = low t d Z := by
    ext x
    simp only [mem_low,Q,mem_union]
    constructor
    · rintro ⟨⟨hx | hx,h₇⟩,h₅⟩
      · exact ⟨hx,h₇⟩
      · have := hP x hx; omega
    · rintro ⟨hx,h₇⟩
      have := hZ x hx
      exact ⟨⟨.inl hx,h₇⟩,by omega⟩
  have e₆ : high t c Q = high t c Z := by
    ext x
    simp only [mem_high,Q,mem_union]
    constructor
    · rintro ⟨hx | hx,h₇⟩
      · exact ⟨hx,h₇⟩
      · have := hP x hx; omega
    · exact fun ⟨hx,h₇⟩ => ⟨.inl hx,h₇⟩
  have key : loglaw ν (Z ∪ P) - loglaw ν Z - loglaw ν P = slit ν t c d Q + slit ν t (a+1) (τ-1) (low t d Q) -
      slit ν t c d Z - loglaw ν ∅ := by
    change loglaw ν Q - loglaw ν Z - loglaw ν P = _
    simp only [slit,e₂,e₃,e₄,e₅,e₆]
    abel
  rw [key]
  exact ((p₁.add p₂).sub p₃).sub (small_const ν t s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
