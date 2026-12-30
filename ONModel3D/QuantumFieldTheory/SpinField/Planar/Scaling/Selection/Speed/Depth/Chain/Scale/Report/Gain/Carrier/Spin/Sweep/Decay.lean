module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Uniform
import Mathlib.Tactic.Positivity

/-! A recorded kernel has the same columns in every moment estimate.
They are uniquely determined by the observed coefficients. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Feedback Couple
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (power)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I]

private theorem basis_size (y : I) : ‖(Pi.single y 1 : I → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  by_cases hj : j = y
  · subst j
    rw [Pi.single_eq_same,norm_one]
  rw [Pi.single_eq_of_ne hj,norm_zero]
  exact zero_le_one

theorem Stage.recorded_decay {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ m : ℕ, ∀ {C : ℝ}, 0 < C →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      [Nonempty B] {s n : ℕ} {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B}
      {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → (I → ℝ) → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → (I → ℝ)} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ → 2*((width m:ℝ)^3*H*η) ≤ 1 →
      ∀ {Λ : ∀ i, (I → ℝ) →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      (∀ i < n, ∀ x, low i x ∈ Even ν) → (∀ g b, c.mass (β g b) = c.mass b) →
      ∀ {M : ℕ → ℕ → (I → ℝ) →ₗ[ℝ] I → ℝ}
        {L : ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (q (j+1))}
        {b : ℕ → ℕ → I → ℝ} {W : ∀ _ j : ℕ, Hilbert (q (j+1))}
        {Z : ∀ j : ℕ, Hilbert (q (j+1))},
        (∀ a < n, ∀ y : I, ∀ l, M a (a+l+1) (Pi.single y 1) =
          kernelAt m (fun j => width (ℓ j)) low coef a (Pi.single y 1) l) →
        Expansion (q := fun i => q (i+1)) (n := n) (fun i => h.homogeneous (i+1))
          (fun i => (h.reported (i+1)).entries_pos) (fun i hi => h.push (i+1) (by omega))
          (fun i => Λ (i+1)) M L Z b W →
        ∀ i l, i+l+1 ≤ n → ∀ y : I, Decays (q (i+l+1+1)) (2*k) d (D*ρ^l)
          (canon (h.reported (i+l+1+1)).entries_pos (L i (i+l+1) (Pi.single y 1))) := by
  obtain ⟨δ₀,hδ₀,hker⟩ := Stage.kernel_uniform (E := I → ℝ) hν hH hp
  refine ⟨δ₀,hδ₀,fun m {C} hC k hk κ hκ => ?_⟩
  obtain ⟨d,hd,D,hD,ρ,hρ,hker⟩ := hker m hC k hk κ hκ
  refine ⟨d,hd,D,hD,ρ,hρ,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη Λ hΛ hlow hflat M L b W Z hr hx i l hi y
  let x : I → ℝ := Pi.single y 1
  have hx₁ : ‖x‖ ≤ 1 := basis_size y
  have hx₀ : x ≠ 0 := by
    intro he
    have h₁ := congrFun he y
    rw [show x y = 1 from Pi.single_eq_same _ _,Pi.zero_apply] at h₁
    exact one_ne_zero h₁
  have hi' : i < n := by omega
  obtain ⟨a,ha,hc,hf⟩ := hker h hδ hη hΛ hlow hflat hi' x
  have he (r : ℕ) : a (i+r+1+1) = M i (i+r+1) x := by
    rw [show i+r+1+1 = i+1+r+1 by omega,hc hx₀]
    exact (hr i hi' y r).symm
  have agree (r : ℕ) (hn : i+r+1 ≤ n) :
      L i (i+r+1) x = h.run Λ (i+1) (Λ (i+1) x) a (i+r+1+1) := by
    induction r with
    | zero =>
      rw [hx.first i hi',h.run_step le_rfl,h.run_start,ha,map_zero,sub_zero,
        h.next_eq (show i+1 < n+1 by omega)]
    | succ r ih =>
      rw [← Nat.add_assoc i r 1,hx.next i (i+r+1) (by omega) (by omega),
        h.run_step (show i+1 ≤ i+r+1+1 by omega),← ih (by omega),he,
        h.next_eq (show i+r+1+1 < n+1 by omega)]
  have hu := (hf l (by omega)).1
  rw [show i+1+l+1 = i+l+1+1 by omega,← agree l hi] at hu
  exact hu.mono le_rfl le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hD.le hx₁) (pow_nonneg hρ.1.le _))

theorem Stage.low_decay {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ m : ℕ, ∀ {C : ℝ}, 0 < C →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      [Nonempty B] {s n : ℕ} {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B}
      {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → (I → ℝ) → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → (I → ℝ)} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ → 2*((width m:ℝ)^3*H*η) ≤ 1 →
      ∀ {Λ : ∀ i, (I → ℝ) →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      (∀ i < n, ∀ x, low i x ∈ Even ν) →
      (∀ i < n, ∀ x, DependsOn (low i x) (box (width (ℓ i)) : Set Site)) →
      ∀ i < n, ∀ y : I, Decays (q (i+1)) (2*k) d D
        (canon (h.reported (i+1)).entries_pos (Λ (i+1) (Pi.single y 1))) := by
  obtain ⟨δ₀,hδ₀,henter⟩ := Stage.enter_uniform (E := I → ℝ) hν hH hp
  refine ⟨δ₀,hδ₀,fun m {C} hC k hk κ hκ => ?_⟩
  obtain ⟨d,hd,D,hD,ρ,_,henter⟩ := henter m hC k hk κ hκ
  refine ⟨d,hd,D*C,mul_pos hD hC,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη Λ hΛ hlow hs i hi y
  let x : I → ℝ := Pi.single y 1
  have hx₁ : ‖x‖ ≤ 1 := basis_size y
  let V : Ω → B → ℝ := fun _ _ => 0
  have hV : V ∈ 𝒱 i := h.member i V (fun _ => continuous_const)
    (fun _ _ _ _ => rfl) (fun _ => by simp [V]) (fun _ _ _ => rfl)
  have htot (σ : Ω) : total V σ ≤ C := by simpa [total,V] using hC.le
  have hr := h.course.removal i hi
  have hb (σ : Ω) : |low i x σ| ≤ C := (hr.size x σ).trans (mul_le_of_le_one_right hC.le hx₁)
  obtain ⟨b,_,_,hG⟩ := henter h hδ hη hΛ (a₀ := i+1) (a := i) le_rfl hi.le
    (G := Λ (i+1) x) (hlow i hi x) (hs i hi x) hV hC hb htot
    (fun b _ => by rw [h.run_start]; exact hΛ i hi x)
  have hg := (hG 0 (by omega)).1
  rw [Nat.add_zero,h.run_start,pow_zero,mul_one] at hg
  exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
