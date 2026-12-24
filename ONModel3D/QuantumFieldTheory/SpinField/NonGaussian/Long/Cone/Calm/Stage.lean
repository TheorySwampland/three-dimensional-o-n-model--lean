module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Pay
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Piece

/-! One layer of the chosen set: sites with good pads and good rings at the pad
scale 2^j, at most n of them. Its marks after the prefix are a small multiple of
the load, the large event of the set, and, divided by a power of the linear
scale, the legs to the panel, one largest cell for the rings, one clock for the
pads and one largest cell with free clocks for the tuples which are not
separated, all read on the whole path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Arm Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive Relative
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site}

theorem measurable_stop_div {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
    (τ : I → ℝ≥0∞) {F : Reading I} (hF : Measurable F) (u : I) :
    Measurable fun r => stop g τ F u r / Z g r :=
  (measurable_stop g τ hF u).mul (measurable_Z g).inv

/-- The weights of a finite set of sites. -/
def onSet (A : Finset ↥Λ) : ↥Λ → ℝ≥0∞ := fun b => if b ∈ A then 1 else 0

theorem onSet_sum (A : Finset ↥Λ) (F : ↥Λ → ℝ≥0∞) : ∑ b, onSet A b * F b = ∑ b ∈ A, F b := by
  simp only [onSet,ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]

/-- The whole-path reading of the tuples which are not separated. -/
def crossing (q : ↥Λ → ℝ) (Ball : Finset ↥Λ) (o : Site) (ic nc m : ℕ) : Reading ↥Λ := fun s =>
  ((((m+1:ℕ):ℝ≥0∞)+1)^2 + (((m+1:ℕ):ℝ≥0∞)+1)) * (27 * cellMax o ic nc s) *
    (∑ x ∈ Ball, ENNReal.ofReal (q x - s x))^(m+1)

theorem measurable_crossing (q : ↥Λ → ℝ) (Ball : Finset ↥Λ) (o : Site) (ic nc m : ℕ) :
    Measurable (crossing q Ball o ic nc m) := by
  have h₁ := measurable_cellMax (Λ := Λ) o ic nc
  have h₂ : Measurable fun s : ↥Λ → ℝ => ∑ x ∈ Ball, ENNReal.ofReal (q x - s x) :=
    Finset.measurable_sum _ fun x _ => (show Measurable fun s : ↥Λ → ℝ => q x - s x by fun_prop).ennreal_ofReal
  exact (measurable_const.mul (h₁.const_mul _)).mul (h₂.pow_const _)

/-- The clock of the ball on the whole path. -/
def ballClock (q : ↥Λ → ℝ) (Ball : Finset ↥Λ) : Reading ↥Λ :=
  fun s => ∑ x ∈ Ball, ENNReal.ofReal (q x - s x)

theorem measurable_ballClock (q : ↥Λ → ℝ) (Ball : Finset ↥Λ) : Measurable (ballClock q Ball) :=
  Finset.measurable_sum _ fun x _ => (show Measurable fun s : ↥Λ → ℝ => q x - s x by fun_prop).ennreal_ofReal

open scoped Classical in
/-- One layer of good sites with at most n sites, against readings of the whole path. -/
theorem stage (hν : IsFreeBoundaryState betaChi ν) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {D : ℕ} {C : ℝ}, 0 < D → 0 < C → ∀ {Λ : Finset Site} {q : ↥Λ → ℝ}
      (h0 : (0:Site) ∈ Λ) {Pool : Set ↥Λ} {σ τ : ↥Λ → ℝ≥0∞} {l : List (↥Λ → ℝ≥0∞)}
      {P : (↥Λ → ℝ) → Set ↥Λ} {Ball Pn : Finset ↥Λ} {φ lam : ↥Λ → ℝ} {ω R ε : ℝ}
      {ℓ j n ic nc ic' nc' : ℕ} {o : Site} {c : ℝ≥0∞}, 0 ≤ lam →
      (∀ b, τ b ≠ 0 → Priced ν ρ (m+2) D C h0 q Pool b ℓ j (lam b)) → (∀ r, ∀ x ∈ P r, x ∈ Pool) →
      0 ≤ q → q ≤ 1 → Seen P → 0 < ℓ → 0 < R → 0 ≤ φ → 0 ≤ ω →
      (∀ x, φ x ≤ ω) → 0 < ε →
      (∀ r, 0 ≤ r → r ≤ q → GoodPads ν r h0 (Finset.univ.filter (· ∈ P r)) (axisPad ν r h0 j) j ∧
        (∀ x ∈ P r, R ≤ around (freeGraph betaChi_pos.le Λ) (ring Λ j) r x) ∧ ∀ x ∈ P r, x ∈ Ball) →
      Ball ⊆ Pn → (∀ x ∈ Ball, ring Λ j x ⊆ Pn) →
      (∀ y ∈ Ball, y.val + axisStep j ∈ points Pn ∧ y.val - axisStep j ∈ points Pn) →
      2*2^j + 1 ≤ 2^ic → (∀ y ∈ Ball, y.val ∈ block o (ic+nc)) →
      D*ℓ + 2*ℓ ≤ 2^ic' → (∀ y ∈ Ball, y.val ∈ block o (ic'+nc')) → c ≠ 0 → c ≠ ⊤ →
      mass (freeGraph betaChi_pos.le Λ) σ l (fun u r => ∑ y, (P r).indicator
          (fun y => ENNReal.ofReal (φ y) * beat (freeGraph betaChi_pos.le Λ) τ u y r) y) q ≤
        ENNReal.ofReal ε * load (freeGraph betaChi_pos.le Λ) σ l τ q +
          ENNReal.ofReal (ε^(m+1))⁻¹ * ((∑ b, τ b * ENNReal.ofReal (lam b)) *
              (ENNReal.ofReal (legCoef ν ρ C C' ω R m n ℓ j) *
                  load (freeGraph betaChi_pos.le Λ) σ l (onSet Pn) q +
                54 * ENNReal.ofReal (ringCoef ν ρ C ω R m n ℓ j) *
                  final (freeGraph betaChi_pos.le Λ) σ l (onSet Pn) (cellMax o ic nc) q +
                4 * ENNReal.ofReal (padCoef ν ρ C ω m n ℓ j) *
                  final (freeGraph betaChi_pos.le Λ) σ l (onSet Pn) (ballClock q Ball) q) +
            ENNReal.ofReal (ω^(m+2)) *
              final (freeGraph betaChi_pos.le Λ) σ l τ (crossing q Ball o ic' nc' m) q) +
          (c * mass (freeGraph betaChi_pos.le Λ) σ l
              (fun u r => crowd P n r * leg (freeGraph betaChi_pos.le Λ) τ u r) q +
            c⁻¹ * final (freeGraph betaChi_pos.le Λ) σ l τ
              (fun s => lag (fun y => ENNReal.ofReal (φ y)) q s *
                lag (fun y => ENNReal.ofReal (φ y)) q s) q) := by
  obtain ⟨C',hC',hap⟩ := apart hν hρ hρ' m
  refine ⟨C',hC',?_⟩
  intro D C hD hC Λ q h0 Pool σ τ l P Ball Pn φ lam ω R ε ℓ j n ic nc ic' nc' o c hlam hT hPool hq hq1
    hP hℓ0 hR hφ hω hφω hε
    hgood hBP hring hpad hic hblock hic' hblock' hc hc'
  set G := freeGraph betaChi_pos.le Λ
  set Φ : ↥Λ → Reading ↥Λ := fun u r => (∑ b, τ b * ENNReal.ofReal (lam b)) *
      (ENNReal.ofReal (legCoef ν ρ C C' ω R m n ℓ j) * leg G (onSet Pn) u r +
        54 * ENNReal.ofReal (ringCoef ν ρ C ω R m n ℓ j) *
          (stop G (onSet Pn) (fun s => cellMax o ic nc s * Z G s) u r / Z G r) +
        4 * ENNReal.ofReal (padCoef ν ρ C ω m n ℓ j) *
          (stop G (onSet Pn) (fun s => ballClock q Ball s * Z G s) u r / Z G r)) +
      ENNReal.ofReal (ω^(m+2)) * (stop G τ (fun s => crossing q Ball o ic' nc' m s * Z G s) u r / Z G r)
  have hZ := measurable_Z G
  have hm₁ (u : ↥Λ) : Measurable fun r => ENNReal.ofReal (legCoef ν ρ C C' ω R m n ℓ j) *
      leg G (onSet Pn) u r := (measurable_leg G _ u).const_mul _
  have hm₂ (u : ↥Λ) : Measurable fun r => 54 * ENNReal.ofReal (ringCoef ν ρ C ω R m n ℓ j) *
      (stop G (onSet Pn) (fun s => cellMax o ic nc s * Z G s) u r / Z G r) :=
    (measurable_stop_div G _ ((measurable_cellMax o ic nc).mul hZ) u).const_mul _
  have hm₃ (u : ↥Λ) : Measurable fun r => 4 * ENNReal.ofReal (padCoef ν ρ C ω m n ℓ j) *
      (stop G (onSet Pn) (fun s => ballClock q Ball s * Z G s) u r / Z G r) :=
    (measurable_stop_div G _ ((measurable_ballClock q Ball).mul hZ) u).const_mul _
  have hm₄ (u : ↥Λ) : Measurable fun r => stop G τ (fun s => crossing q Ball o ic' nc' m s * Z G s) u r /
      Z G r := measurable_stop_div G _ ((measurable_crossing q Ball o ic' nc' m).mul hZ) u
  have hΦ (u : ↥Λ) : Measurable (Φ u) :=
    ((((hm₁ u).add (hm₂ u)).add (hm₃ u)).const_mul _).add ((hm₄ u).const_mul _)
  have hpt (u : ↥Λ) (r : ↥Λ → ℝ) (hr : 0 ≤ r) (hrq : r ≤ q) (hn : count P r ≤ n) :
      ∑ b, τ b * ENNReal.ofReal (∑ t : Fin (m+2) → ↥Λ, (∏ k, (P r).indicator φ (t k)) *
        ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law G r u b) ≤ Φ u r := by
    obtain ⟨hpads,hrg,hball⟩ := hgood r hr hrq
    refine (hap hD hC h0 (Pool := Pool) (lam := lam) (P := P r) (Ball := Ball) (u := u) (τ := τ) (φ := φ) (ω := ω) (R := R) (ℓ := ℓ)
      (j := j) (n := n) (ic := ic') (nc := nc') (o := o) hlam hT (hPool r) hr hrq hq1 hℓ0 hR hφ hω hφω hpads hrg
      hball hn hic' hblock').trans (add_le_add ?_ ?_)
    · refine mul_le_mul' le_rfl ?_
      refine (owed_split hν hC hC'.le hω hR hr h0 Ball u m n ℓ j).trans ?_
      have h₁ : ∑ x ∈ Ball, ENNReal.ofReal (response G r u x) ≤ leg G (onSet Pn) u r := by
        rw [leg,onSet_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hBP fun _ _ _ => zero_le
      have h₂ : ∑ x ∈ Ball, ∑ z ∈ ring Λ j x, ENNReal.ofReal (pairResponse G r u z x) ≤
          54 * (stop G (onSet Pn) (fun s => cellMax o ic nc s * Z G s) u r / Z G r) := by
        rw [← law_stop G (measurable_cellMax o ic nc),onSet_sum]
        exact ring_stop hr hrq hq1 hic hblock hring u
      have h₃ : (∑ y ∈ Ball, ∑ x ∈ Ball, ENNReal.ofReal (pairResponse G r u
            (retract h0 (y.val + axisStep j)) x) +
          ∑ y ∈ Ball, ∑ x ∈ Ball, ENNReal.ofReal (pairResponse G r u
            (retract h0 (y.val - axisStep j)) x)) ≤
          4 * (stop G (onSet Pn) (fun s => ballClock q Ball s * Z G s) u r / Z G r) := by
        rw [← law_stop G (measurable_ballClock q Ball),onSet_sum,show (4:ℝ≥0∞) = 2 + 2 by norm_num,
          add_mul]
        refine add_le_add (pad_stop hr hrq h0 (fun y hy => (hpad y hy).1) u) ?_
        simp only [sub_eq_add_neg]
        exact pad_stop hr hrq h0 (fun y hy => by rw [← sub_eq_add_neg]; exact (hpad y hy).2) u
      calc _ ≤ ENNReal.ofReal (legCoef ν ρ C C' ω R m n ℓ j) * leg G (onSet Pn) u r +
            ENNReal.ofReal (ringCoef ν ρ C ω R m n ℓ j) *
              (54 * (stop G (onSet Pn) (fun s => cellMax o ic nc s * Z G s) u r / Z G r)) +
            ENNReal.ofReal (padCoef ν ρ C ω m n ℓ j) *
              (4 * (stop G (onSet Pn) (fun s => ballClock q Ball s * Z G s) u r / Z G r)) := by
            gcongr
        _ = _ := by ring
    · refine mul_le_mul' le_rfl (le_of_eq ?_)
      exact law_stop G (measurable_crossing q Ball o ic' nc' m) τ u r
  have hpiece := piece G (σ := σ) (l := l) hq hq1 hP n hφ hε (show 1 ≤ m+2 by omega) hΦ hpt hc hc'
  rw [show m + 2 - 1 = m + 1 by omega] at hpiece
  refine hpiece.trans (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (le_of_eq ?_))) le_rfl)
  have hS (τ' : ↥Λ → ℝ≥0∞) {F : Reading ↥Λ} :
      mass G σ l (fun u r => stop G τ' (fun s => F s * Z G s) u r / Z G r) q = final G σ l τ' F q :=
    mass_stop G
  set L₁ : ↥Λ → Reading ↥Λ := fun u r => leg G (onSet Pn) u r
  set L₂ : ↥Λ → Reading ↥Λ := fun u r => stop G (onSet Pn) (fun s => cellMax o ic nc s * Z G s) u r / Z G r
  set L₃ : ↥Λ → Reading ↥Λ := fun u r => stop G (onSet Pn) (fun s => ballClock q Ball s * Z G s) u r / Z G r
  set L₄ : ↥Λ → Reading ↥Λ := fun u r =>
    stop G τ (fun s => crossing q Ball o ic' nc' m s * Z G s) u r / Z G r
  have h₁ : ∀ u, Measurable (L₁ u) := measurable_leg G _
  have h₂ : ∀ u, Measurable (L₂ u) := fun u =>
    measurable_stop_div G _ ((measurable_cellMax o ic nc).mul hZ) u
  have h₃ : ∀ u, Measurable (L₃ u) := fun u =>
    measurable_stop_div G _ ((measurable_ballClock q Ball).mul hZ) u
  set c₁ := ENNReal.ofReal (legCoef ν ρ C C' ω R m n ℓ j)
  set c₂ := 54 * ENNReal.ofReal (ringCoef ν ρ C ω R m n ℓ j)
  set c₃ := 4 * ENNReal.ofReal (padCoef ν ρ C ω m n ℓ j)
  set A : ↥Λ → Reading ↥Λ := fun u r => c₁ * L₁ u r + c₂ * L₂ u r + c₃ * L₃ u r
  have hA : ∀ u, Measurable (A u) := fun u =>
    (((h₁ u).const_mul c₁).add ((h₂ u).const_mul c₂)).add ((h₃ u).const_mul c₃)
  have eΦ : Φ = fun u r => (∑ b, τ b * ENNReal.ofReal (lam b)) * A u r + ENNReal.ofReal (ω^(m+2)) * L₄ u r := rfl
  rw [eΦ,mass_add G (Φ := fun u r => (∑ b, τ b * ENNReal.ofReal (lam b)) * A u r) (fun u => (hA u).const_mul _),
    mass_scale G (Φ := A) hA,mass_scale G (Φ := L₄) hm₄]
  have eA : mass G σ l A q = c₁ * mass G σ l L₁ q + c₂ * mass G σ l L₂ q + c₃ * mass G σ l L₃ q := by
    rw [mass_add G (Φ := fun u r => c₁ * L₁ u r + c₂ * L₂ u r) (fun u =>
        ((h₁ u).const_mul c₁).add ((h₂ u).const_mul c₂)),
      mass_add G (Φ := fun u r => c₁ * L₁ u r) (fun u => (h₁ u).const_mul c₁),
      mass_scale G (Φ := L₁) h₁,mass_scale G (Φ := L₂) h₂,mass_scale G (Φ := L₃) h₃]
  rw [eA,hS,hS,hS]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
