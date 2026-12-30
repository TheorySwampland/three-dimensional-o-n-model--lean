module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Spread
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Every
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The evolution of the functions which are removed. They enter the
chain one level later and decay from there on like every other input. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Feedback
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

theorem wall_bound {X : Ω → ℝ} {M : ℝ} (hM : ∀ σ, |X σ| ≤ M) (r : ℕ) (σ : Ω) : |fromWall r X σ| ≤ M := by
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (.of_forall fun τ => abs_nonneg _)
    (integrable_const M) (.of_forall hM)).trans_eq ?_)
  rw [integral_const,probReal_univ,one_smul]

/-- A vector enters the chain at level `a+1` with a known state. -/
theorem Stage.enter_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ m : ℕ, ∀ {C : ℝ}, 0 < C →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      [Nonempty B] {s n : ℕ} {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B}
      {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ → 2*((width m:ℝ)^3*H*η) ≤ 1 →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      ∀ {a₀ a : ℕ}, a₀ ≤ a+1 → a ≤ n → ∀ {G : Hilbert (q a₀)} {X : Ω → ℝ} {V : Ω → B → ℝ} {L : ℝ},
      X ∈ Even ν → DependsOn X (box (width (ℓ a)) : Set Site) → V ∈ 𝒱 a → 0 < L → (∀ σ, |X σ| ≤ L) →
      (∀ σ, total V σ ≤ L) → (∀ b : ℕ → E, (∀ j < a+1, b j = 0) → Reads (reader (P (a+1))) ν
        (h.run Λ a₀ G b (a+1)) (spread (grid (width (ℓ a)) m) X) V) →
      ∃ b : ℕ → E, (∀ j < a+1, b j = 0) ∧
        (∀ l, b (a+l+1) = coef (a+l) (hiddenAt m (fun j => width (ℓ j)) low coef a X l)) ∧
        ∀ l, a+l ≤ n →
        Decays (q (a+l+1)) (2*k) d (D*L*ρ^l)
          (canon (h.reported (a+l+1)).entries_pos (h.run Λ a₀ G b (a+l+1))) ∧
        (a+l < n → ‖b (a+l+1)‖ ≤ C*L*(1/2)^l) := by
  obtain ⟨δ₀,hδ₀,hdecay⟩ := letter_decay_uniform (E := E) hν hH hp
  refine ⟨δ₀,hδ₀,fun m {C} hC k hk κ hκ => ?_⟩
  have hq : 0 < 17*width m := Nat.mul_pos (by norm_num) (width_pos m)
  obtain ⟨d,hd,D,hD,ρ,hρ,hdecay⟩ := hdecay hq m hC k hk κ hκ
  refine ⟨d,hd,D,hD,ρ,hρ,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη Λ hΛ a₀ a ha₀ ha G X V L hX hXs hV hL hXb
    hVb hreads
  let S (i : ℕ) := evolve K c (fun l => ℓ (a+l+1)) (fun l => width (ℓ (a+l)))
    (fun l => width (ℓ (a+l))) (fun l => reader (P (a+l+1))) (fun l => low (a+l))
    (fun l => coef (a+l)) X V i
  let b (i : ℕ) : E := if a+1 ≤ i then coef (i-1) (S (i-1-a)).1 else 0
  have hb₀ (i : ℕ) (hi : i < a+1) : b i = 0 := ite_eq_right (by omega)
  have hb (i : ℕ) : b (a+i+1) = coef (a+i) (S i).1 := by
    have h₁ : b (a+i+1) = coef (a+i+1-1) (S (a+i+1-1-a)).1 := ite_eq_left (by omega)
    rw [h₁,Nat.add_sub_cancel,Nat.add_sub_cancel_left]
  have hresult := hdecay (fun i => h.reported (a+i+1)) (fun i => h.homogeneous (a+i+1))
    (fun i (hi : i < n-a) => h.push (a+i+1) (by omega))
    (Λ := fun i x => Λ (a+i+1) x) (fun i => h.run Λ a₀ G b (a+i+1)) hδ
    (h.course.shift (a := a) (n' := n-a) (by omega)) (by
      change width (ℓ a)*m ≤ ℓ (a+1)
      rw [h.grow,Nat.mul_comm]
      exact Nat.le_add_right _ _) hη hX (Even.bounded hX) hXs hV hL hXb hVb
    (fun i hi x => hΛ (a+i) (by omega) x) (hreads b hb₀) (fun i hi => by
      change h.run Λ a₀ G b (a+i+1+1) = _
      rw [h.run_step (show a₀ ≤ a+i+1 by omega),h.next_eq (show a+i+1 < n+1 by omega),hb i])
  refine ⟨b,hb₀,fun l => ?_,fun l hl => ?_⟩
  · rw [hb]
    exact congrArg (coef (a+l)) (evolve_first m (fun j => width (ℓ j)) low coef K c
      (fun j => ℓ (a+j+1)) (fun j => reader (P (a+j+1))) a X V l)
  obtain ⟨h₁,h₂⟩ := hresult l (by omega)
  refine ⟨h₁,fun hl' => ?_⟩
  rw [hb l]
  exact h₂ (by omega)

theorem Stage.enter_recorded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) (m : ℕ) {C : ℝ}
    (hC : 0 < C) : ∃ δ₀ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      [Nonempty B] {s n : ℕ} {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B}
      {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ → 2*((width m:ℝ)^3*H*η) ≤ 1 →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      ∀ {a₀ a : ℕ}, a₀ ≤ a+1 → a ≤ n → ∀ {G : Hilbert (q a₀)} {X : Ω → ℝ} {V : Ω → B → ℝ} {L : ℝ},
      X ∈ Even ν → DependsOn X (box (width (ℓ a)) : Set Site) → V ∈ 𝒱 a → 0 < L → (∀ σ, |X σ| ≤ L) →
      (∀ σ, total V σ ≤ L) → (∀ b : ℕ → E, (∀ j < a+1, b j = 0) → Reads (reader (P (a+1))) ν
        (h.run Λ a₀ G b (a+1)) (spread (grid (width (ℓ a)) m) X) V) →
      ∃ b : ℕ → E, (∀ j < a+1, b j = 0) ∧
        (∀ l, b (a+l+1) = coef (a+l) (hiddenAt m (fun j => width (ℓ j)) low coef a X l)) ∧
        ∀ l, a+l ≤ n →
        (∃ w, Decays (q (a+l+1)) (2*k) d (D*L*ρ^l) w ∧
          summed (q (a+l+1)) w = h.run Λ a₀ G b (a+l+1)) ∧
        (a+l < n → ‖b (a+l+1)‖ ≤ C*L*(1/2)^l) := by
  obtain ⟨δ₀,hδ₀,henter⟩ := Stage.enter_uniform (E := E) hν hH hp
  refine ⟨δ₀,hδ₀,fun k hk κ hκ => ?_⟩
  obtain ⟨d,hd,D,hD,ρ,hρ,henter⟩ := henter m hC k hk κ hκ
  refine ⟨d,hd,D,hD,ρ,hρ,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη Λ hΛ a₀ a ha₀ ha G X V L hX hXs hV hL hXb
    hVb hreads
  obtain ⟨b,hb,hr,hdecay⟩ := henter h hδ hη hΛ ha₀ ha hX hXs hV hL hXb hVb hreads
  refine ⟨b,hb,hr,fun l hl => ?_⟩
  obtain ⟨h₁,h₂⟩ := hdecay l hl
  exact ⟨⟨_,h₁,(canon_hasSum (h.reported (a+l+1)).entries_pos _ hd (by omega) h₁).tsum_eq⟩,h₂⟩

theorem Stage.enter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) (m : ℕ) {C : ℝ}
    (hC : 0 < C) : ∃ δ₀ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      [Nonempty B] {s n : ℕ} {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B}
      {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ → 2*((width m:ℝ)^3*H*η) ≤ 1 →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      ∀ {a₀ a : ℕ}, a₀ ≤ a+1 → a ≤ n → ∀ {G : Hilbert (q a₀)} {X : Ω → ℝ} {V : Ω → B → ℝ} {L : ℝ},
      X ∈ Even ν → DependsOn X (box (width (ℓ a)) : Set Site) → V ∈ 𝒱 a → 0 < L → (∀ σ, |X σ| ≤ L) →
      (∀ σ, total V σ ≤ L) → (∀ b : ℕ → E, (∀ j < a+1, b j = 0) → Reads (reader (P (a+1))) ν
        (h.run Λ a₀ G b (a+1)) (spread (grid (width (ℓ a)) m) X) V) →
      ∃ b : ℕ → E, (∀ j < a+1, b j = 0) ∧ ∀ l, a+l ≤ n →
        (∃ w, Decays (q (a+l+1)) (2*k) d (D*L*ρ^l) w ∧
          summed (q (a+l+1)) w = h.run Λ a₀ G b (a+l+1)) ∧
        (a+l < n → ‖b (a+l+1)‖ ≤ C*L*(1/2)^l) := by
  obtain ⟨δ₀,hδ₀,henter⟩ := Stage.enter_recorded (E := E) hν hH hp m hC
  refine ⟨δ₀,hδ₀,fun k hk κ hκ => ?_⟩
  obtain ⟨d,hd,D,hD,ρ,hρ,henter⟩ := henter k hk κ hκ
  refine ⟨d,hd,D,hD,ρ,hρ,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη Λ hΛ a₀ a ha₀ ha G X V L hX hXs hV hL hXb
    hVb hreads
  obtain ⟨b,hb,_,hdecay⟩ := henter h hδ hη hΛ ha₀ ha hX hXs hV hL hXb hVb hreads
  exact ⟨b,hb,hdecay⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
