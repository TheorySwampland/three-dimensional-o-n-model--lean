module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Clock

/-! A single layer of sites selected at a stopping time. Pair
comparisons are confined to the panel, while the incoming vertex
can be anywhere on the original graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Chain Relative
open Relative.Probe (frame)
open Relative.Weak (Spaced)
open Threshold (axial)
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal

open Long.Cone.Order Bridge.Chain.Marks
open Adaptive (around axisStep lapse)
open Long.Cone.Calm (piece count crowd mass_stop measurable_stop_div legCoef ringCoef padCoef law_stop)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

open scoped Classical in
/-- One layer of good sites with at most n sites, against readings of the whole path. -/
theorem stage (hν : IsFreeBoundaryState betaChi ν) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {D : ℕ} {C : ℝ}, 0 < D → 0 < C → ∀ {S : Arrival} {v : ℕ},
      Indexed S → frame S.o v ⊆ domain S → Comparable ν S v → ∀ {Pool : Set S.I} {σ τ : S.I → ℝ≥0∞} {l : List (S.I → ℝ≥0∞)}
      {P : (S.I → ℝ) → Set S.I} {Ball : Finset S.I} {φ lam : S.I → ℝ} {ω R ε : ℝ}
      {ℓ j n ic nc ic' nc' : ℕ} {o : Site} {c : ℝ≥0∞}, 0 ≤ lam →
      (∀ b, τ b ≠ 0 → Priced ν ρ (m+2) D C S v Pool b ℓ j (lam b/16)) → (∀ r, ∀ x ∈ P r, x ∈ Pool) →
      0 ≤ S.q → S.q ≤ 1 → Seen P → 0 < ℓ → 0 < R → 0 ≤ φ → 0 ≤ ω →
      (∀ x, φ x ≤ ω) → 0 < ε →
      (∀ r, 0 ≤ r → r ≤ S.q → GoodPads ν S v r (Finset.univ.filter (· ∈ P r)) (axisPad ν S r j) j ∧
        (∀ x ∈ P r, R ≤ around S.graph (ring S j) r x) ∧ ∀ x ∈ P r, x ∈ Ball) →
      Ball ⊆ (S.panel v) → (∀ x ∈ Ball, ring S j x ⊆ (S.panel v)) →
      (∀ y ∈ Ball, (S.loc y) + axisStep j ∈ frame S.o v ∧ (S.loc y) - axisStep j ∈ frame S.o v) →
      2*2^j + 1 ≤ 2^ic → (∀ y ∈ Ball, (S.loc y) ∈ block o (ic+nc)) →
      D*ℓ + 2*ℓ ≤ 2^ic' → (∀ y ∈ Ball, (S.loc y) ∈ block o (ic'+nc')) → c ≠ 0 → c ≠ ⊤ →
      Long.Cone.Order.mass S.graph σ l (fun u r => ∑ y, (P r).indicator
          (fun y => ENNReal.ofReal (φ y) * beat S.graph τ u y r) y) S.q ≤
        ENNReal.ofReal ε * load S.graph σ l τ S.q +
          ENNReal.ofReal (ε^(m+1))⁻¹ * ((∑ b, τ b * ENNReal.ofReal (lam b)) *
              (ENNReal.ofReal (legCoef ν ρ C C' ω R m n ℓ j) *
                  load S.graph σ l (onSet (S.panel v)) S.q +
                54 * ENNReal.ofReal (ringCoef ν ρ C ω R m n ℓ j) *
                  final S.graph σ l (onSet (S.panel v)) (cellMax S o ic nc) S.q +
                4 * ENNReal.ofReal (padCoef ν ρ C ω m n ℓ j) *
                  final S.graph σ l (onSet (S.panel v)) (ballClock S.q Ball) S.q) +
            ENNReal.ofReal (ω^(m+2)) *
              final S.graph σ l τ (crossing S S.q Ball o ic' nc' m) S.q) +
          (c * Long.Cone.Order.mass S.graph σ l
              (fun u r => crowd P n r * leg S.graph τ u r) S.q +
            c⁻¹ * final S.graph σ l τ
              (fun s => lag (fun y => ENNReal.ofReal (φ y)) S.q s *
                lag (fun y => ENNReal.ofReal (φ y)) S.q s) S.q) := by
  obtain ⟨C',hC',hap⟩ := apart hν hρ hρ' m
  refine ⟨C',hC',?_⟩
  intro D C hD hC S v hi hf hcmp Pool σ τ l P Ball φ lam ω R ε ℓ j n ic nc ic' nc' o c hlam hT hPool hq hq1
    hP hℓ0 hR hφ hω hφω hε
    hgood hBP hring hpad hic hblock hic' hblock' hc hc'
  have hpad' (y : S.I) (hy : y ∈ Ball) :
      S.loc y + axisStep j ∈ (S.panel v).image S.loc ∧
      S.loc y - axisStep j ∈ (S.panel v).image S.loc := by
    have hm (z : Site) (hz : z ∈ frame S.o v) : z ∈ (S.panel v).image S.loc := by
      have he := hi.right (hf hz)
      exact Finset.mem_image.mpr ⟨S.P z,Arrival.mem_panel.mpr (by rwa [he]),he⟩
    exact ⟨hm _ (hpad y hy).1,hm _ (hpad y hy).2⟩
  set G := S.graph
  set Φ : S.I → Reading S.I := fun u r => (∑ b, τ b * ENNReal.ofReal (lam b)) *
      (ENNReal.ofReal (legCoef ν ρ C C' ω R m n ℓ j) * leg G (onSet (S.panel v)) u r +
        54 * ENNReal.ofReal (ringCoef ν ρ C ω R m n ℓ j) *
          (stop G (onSet (S.panel v)) (fun s => cellMax S o ic nc s * Z G s) u r / Z G r) +
        4 * ENNReal.ofReal (padCoef ν ρ C ω m n ℓ j) *
          (stop G (onSet (S.panel v)) (fun s => ballClock S.q Ball s * Z G s) u r / Z G r)) +
      ENNReal.ofReal (ω^(m+2)) * (stop G τ (fun s => crossing S S.q Ball o ic' nc' m s * Z G s) u r / Z G r)
  have hZ := measurable_Z G
  have hm₁ (u : S.I) : Measurable fun r => ENNReal.ofReal (legCoef ν ρ C C' ω R m n ℓ j) *
      leg G (onSet (S.panel v)) u r := (measurable_leg G _ u).const_mul _
  have hm₂ (u : S.I) : Measurable fun r => 54 * ENNReal.ofReal (ringCoef ν ρ C ω R m n ℓ j) *
      (stop G (onSet (S.panel v)) (fun s => cellMax S o ic nc s * Z G s) u r / Z G r) :=
    (measurable_stop_div G _ ((measurable_cellMax S o ic nc).mul hZ) u).const_mul _
  have hm₃ (u : S.I) : Measurable fun r => 4 * ENNReal.ofReal (padCoef ν ρ C ω m n ℓ j) *
      (stop G (onSet (S.panel v)) (fun s => ballClock S.q Ball s * Z G s) u r / Z G r) :=
    (measurable_stop_div G _ ((measurable_ballClock S.q Ball).mul hZ) u).const_mul _
  have hm₄ (u : S.I) : Measurable fun r => stop G τ (fun s => crossing S S.q Ball o ic' nc' m s * Z G s) u r /
      Z G r := measurable_stop_div G _ ((measurable_crossing S S.q Ball o ic' nc' m).mul hZ) u
  have hΦ (u : S.I) : Measurable (Φ u) :=
    ((((hm₁ u).add (hm₂ u)).add (hm₃ u)).const_mul _).add ((hm₄ u).const_mul _)
  have hpt (u : S.I) (r : S.I → ℝ) (hr : 0 ≤ r) (hrq : r ≤ S.q) (hn : count P r ≤ n) :
      ∑ b, τ b * ENNReal.ofReal (∑ t : Fin (m+2) → S.I, (∏ k, (P r).indicator φ (t k)) *
        ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law G r u b) ≤ Φ u r := by
    obtain ⟨hpads,hrg,hball⟩ := hgood r hr hrq
    refine (hap hD hC hi hf hcmp (Pool := Pool) (lam := lam) (P := P r) (Ball := Ball) (u := u) (τ := τ) (φ := φ) (ω := ω) (R := R) (ℓ := ℓ)
      (j := j) (n := n) (ic := ic') (nc := nc') (o := o) hlam hT (hPool r) hr hrq hq1 hℓ0 hR hφ hω hφω hpads hrg
      hball hn hic' (fun z hz => ⟨hBP hz,hring z hz⟩) hblock').trans (add_le_add ?_ ?_)
    · refine mul_le_mul' le_rfl ?_
      refine (owed_split (S := S) hν hC hC'.le hω hR hr Ball u m n ℓ j).trans ?_
      have h₁ : ∑ x ∈ Ball, ENNReal.ofReal (response G r u x) ≤ leg G (onSet (S.panel v)) u r := by
        rw [leg,onSet_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hBP fun _ _ _ => zero_le
      have h₂ : ∑ x ∈ Ball, ∑ z ∈ ring S j x, ENNReal.ofReal (pairResponse G r u z x) ≤
          54 * (stop G (onSet (S.panel v)) (fun s => cellMax S o ic nc s * Z G s) u r / Z G r) := by
        rw [← law_stop G (measurable_cellMax S o ic nc),onSet_sum]
        exact ring_stop (S := S) hr hrq hq1 hic hblock hring u
      have h₃ : (∑ y ∈ Ball, ∑ x ∈ Ball, ENNReal.ofReal (pairResponse G r u
            (S.P ((S.loc y) + axisStep j)) x) +
          ∑ y ∈ Ball, ∑ x ∈ Ball, ENNReal.ofReal (pairResponse G r u
            (S.P ((S.loc y) - axisStep j)) x)) ≤
          4 * (stop G (onSet (S.panel v)) (fun s => ballClock S.q Ball s * Z G s) u r / Z G r) := by
        rw [← law_stop G (measurable_ballClock S.q Ball),onSet_sum,show (4:ℝ≥0∞) = 2 + 2 by norm_num,
          add_mul]
        refine add_le_add (pad_stop hr hrq hi (fun y hy => (hpad' y hy).1) u) ?_
        simp only [sub_eq_add_neg]
        exact pad_stop hr hrq hi (fun y hy => by rw [← sub_eq_add_neg]; exact (hpad' y hy).2) u
      calc _ ≤ ENNReal.ofReal (legCoef ν ρ C C' ω R m n ℓ j) * leg G (onSet (S.panel v)) u r +
            ENNReal.ofReal (ringCoef ν ρ C ω R m n ℓ j) *
              (54 * (stop G (onSet (S.panel v)) (fun s => cellMax S o ic nc s * Z G s) u r / Z G r)) +
            ENNReal.ofReal (padCoef ν ρ C ω m n ℓ j) *
              (4 * (stop G (onSet (S.panel v)) (fun s => ballClock S.q Ball s * Z G s) u r / Z G r)) := by
            gcongr
        _ = _ := by ring
    · refine mul_le_mul' le_rfl (le_of_eq ?_)
      exact law_stop G (measurable_crossing S S.q Ball o ic' nc' m) τ u r
  have hpiece := piece G (σ := σ) (l := l) hq hq1 hP n hφ hε (show 1 ≤ m+2 by omega) hΦ hpt hc hc'
  rw [show m + 2 - 1 = m + 1 by omega] at hpiece
  refine hpiece.trans (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (le_of_eq ?_))) le_rfl)
  have hS (τ' : S.I → ℝ≥0∞) {F : Reading S.I} :
      Long.Cone.Order.mass G σ l (fun u r => stop G τ' (fun s => F s * Z G s) u r / Z G r) S.q = final G σ l τ' F S.q :=
    mass_stop G
  set L₁ : S.I → Reading S.I := fun u r => leg G (onSet (S.panel v)) u r
  set L₂ : S.I → Reading S.I := fun u r => stop G (onSet (S.panel v)) (fun s => cellMax S o ic nc s * Z G s) u r / Z G r
  set L₃ : S.I → Reading S.I := fun u r => stop G (onSet (S.panel v)) (fun s => ballClock S.q Ball s * Z G s) u r / Z G r
  set L₄ : S.I → Reading S.I := fun u r =>
    stop G τ (fun s => crossing S S.q Ball o ic' nc' m s * Z G s) u r / Z G r
  have h₁ : ∀ u, Measurable (L₁ u) := measurable_leg G _
  have h₂ : ∀ u, Measurable (L₂ u) := fun u =>
    measurable_stop_div G _ ((measurable_cellMax S o ic nc).mul hZ) u
  have h₃ : ∀ u, Measurable (L₃ u) := fun u =>
    measurable_stop_div G _ ((measurable_ballClock S.q Ball).mul hZ) u
  set c₁ := ENNReal.ofReal (legCoef ν ρ C C' ω R m n ℓ j)
  set c₂ := 54 * ENNReal.ofReal (ringCoef ν ρ C ω R m n ℓ j)
  set c₃ := 4 * ENNReal.ofReal (padCoef ν ρ C ω m n ℓ j)
  set A : S.I → Reading S.I := fun u r => c₁ * L₁ u r + c₂ * L₂ u r + c₃ * L₃ u r
  have hA : ∀ u, Measurable (A u) := fun u =>
    (((h₁ u).const_mul c₁).add ((h₂ u).const_mul c₂)).add ((h₃ u).const_mul c₃)
  have eΦ : Φ = fun u r => (∑ b, τ b * ENNReal.ofReal (lam b)) * A u r + ENNReal.ofReal (ω^(m+2)) * L₄ u r := rfl
  rw [eΦ,mass_add G (Φ := fun u r => (∑ b, τ b * ENNReal.ofReal (lam b)) * A u r) (fun u => (hA u).const_mul _),
    mass_scale G (Φ := A) hA,mass_scale G (Φ := L₄) hm₄]
  have eA : Long.Cone.Order.mass G σ l A S.q = c₁ * Long.Cone.Order.mass G σ l L₁ S.q + c₂ * Long.Cone.Order.mass G σ l L₂ S.q + c₃ * Long.Cone.Order.mass G σ l L₃ S.q := by
    rw [mass_add G (Φ := fun u r => c₁ * L₁ u r + c₂ * L₂ u r) (fun u =>
        ((h₁ u).const_mul c₁).add ((h₂ u).const_mul c₂)),
      mass_add G (Φ := fun u r => c₁ * L₁ u r) (fun u => (h₁ u).const_mul c₁),
      mass_scale G (Φ := L₁) h₁,mass_scale G (Φ := L₂) h₂,mass_scale G (Φ := L₃) h₃]
  rw [eA,hS,hS,hS]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
