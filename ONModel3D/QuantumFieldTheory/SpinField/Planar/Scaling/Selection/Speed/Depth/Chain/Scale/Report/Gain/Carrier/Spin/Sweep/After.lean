module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Initial
import Mathlib.Tactic.Positivity

/-! Start the expansion after one genuine observation. This makes
every column, including the first, an actual recorded coefficient. -/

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

theorem Stage.expansion_after {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {m : ℕ}, 1 ≤ m → ∀ {C : ℝ}, 0 < C →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d₀ > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∃ ρ₀ ∈ Set.Ioo (0:ℝ) 1, ∀ d, 0 < d → d ≤ d₀ → ∃ D > (0:ℝ), ∀ N : ℕ, ∃ S > (0:ℝ),
    ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B] {s n : ℕ}
      {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ}
      {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → (I → ℝ) → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → I → ℝ} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ →
      2*((width m:ℝ)^3*H*η) ≤ 1 → (∀ a t : ℕ, a+t < n+1 → ∀ i ≥ 4, Tree.Visits ν (q a).toMeasure id
        (power (Terminal.rule h.interior) t) i δ) →
      ∀ {Λ : ∀ i, (I → ℝ) →ₗ[ℝ] Hilbert (q i)}, Λ 0 = 0 → (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν
        (Λ (i+1) x) (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      (∀ i < n, ∀ x, low i x ∈ Even ν) → (∀ g b, c.mass (β g b) = c.mass b) →
      ∀ {z : ℕ → ∀ r, Word B r → ℝ} {d' : ℝ} {τ e : ℕ → ℝ}, 2*d ≤ d' → (∀ i ≤ n, 0 < e i) →
      (∀ i ≤ n, Admissible β (q (i+1)) ((N+1)*(2*(2*k))) d' (τ i) (z i)) →
      (∀ i ≤ n, (width m:ℝ)^(3*(n+1))*(S*(τ i*(2*τ i/e i)^N)) ≤ e i*ρ₀^(n+1)) →
      ∃ (M : ℕ → ℕ → (I → ℝ) →ₗ[ℝ] I → ℝ) (L : ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (q (j+1)))
        (b : ℕ → ℕ → I → ℝ) (W : ∀ _ j : ℕ, Hilbert (q (j+1)))
        (w : ℕ → ℕ → ∀ r, Word B r → ℝ),
        (∀ a < n, ∀ y : I, ∀ l, M a (a+l+1) (Pi.single y 1) =
          kernelAt m (fun j => width (ℓ j)) low coef a (Pi.single y 1) l) ∧
        Expansion (q := fun i => q (i+1)) (n := n) (fun i => h.homogeneous (i+1))
          (fun i => (h.reported (i+1)).entries_pos) (fun i hi => h.push (i+1) (by omega))
          (fun i => Λ (i+1)) M L
          (fun i => summed (q (i+1)) (z i)) b W ∧
        (∀ j ≤ n, ∀ i < j, ∀ x, Decays (q (j+1)) (2*k) d (D*ρ^(j-i))
          (canon (h.reported (j+1)).entries_pos (L i j (Pi.single x 1)))) ∧
        (∀ j ≤ n, ∀ i ≤ j, Decays (q (j+1)) (2*k) d (D*(e i*ρ^(j-i))) (w i j) ∧
          summed (q (j+1)) (w i j) = W i j) ∧
        (∀ j < n, ∀ i < j, ∀ a, ‖M i j a‖ ≤ D*ρ^(j-i)*‖a‖) ∧
        (∀ j < n, ∀ i ≤ j, ‖b i j‖ ≤ D*(e i*ρ^(j-i))) := by
  obtain ⟨δ₀,hδ₀,h₀⟩ := Stage.expansion_uniform (I := I) hν hH hp
  refine ⟨δ₀,hδ₀,fun {m} hm {C} hC k hk κ hκ => ?_⟩
  obtain ⟨d₀,hd₀,ρ,hρ,ρ₀,hρ₀,h₁⟩ := h₀ hm hC k hk κ hκ
  refine ⟨d₀,hd₀,ρ,hρ,ρ₀,hρ₀,fun d hd hdd => ?_⟩
  obtain ⟨D,hD,h₂⟩ := h₁ d hd hdd
  refine ⟨D,hD,fun N => ?_⟩
  obtain ⟨T,hT,h₃⟩ := h₂ N
  refine ⟨T,hT,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη hvis Λ hΛ₀ hΛ hlow hflat z d' τ e hd' he hz
    hsmall
  let E : ℕ → ℝ := fun i => Nat.casesOn i 1 e
  let A : ℕ → ℝ := fun i => Nat.casesOn i 0 τ
  let Z : ℕ → ∀ r, Word B r → ℝ := fun i => Nat.casesOn i 0 z
  have he' : ∀ i ≤ n+1, 0 < E i := by
    rintro (_|i) hi
    · exact one_pos
    exact he i (by omega)
  have hz' : ∀ i ≤ n+1, Admissible β (q i) ((N+1)*(2*(2*k))) d' (A i) (Z i) := by
    rintro (_|i) hi
    · have hk₀ : 1 ≤ (N+1)*(2*(2*k)) := Nat.mul_pos (Nat.succ_pos N)
        (Nat.mul_pos two_pos (Nat.mul_pos two_pos hk))
      exact ⟨Tier.zero_decays hk₀,fun _ _ _ => rfl,fun r => by simp [Z,wordMean]⟩
    exact hz i (by omega)
  have hsm : ∀ i ≤ n+1, (width m:ℝ)^(3*(n+1))*(T*(A i*(2*A i/E i)^N)) ≤ E i*ρ₀^(n+1) := by
    rintro (_|i) hi
    · have hr := hρ₀.1
      change (width m:ℝ)^(3*(n+1))*(T*(0*(2*0/1)^N)) ≤ 1*ρ₀^(n+1)
      rw [zero_mul,mul_zero,mul_zero]
      positivity
    exact hsmall i (by omega)
  obtain ⟨M,L,b,W,w,hr,hx,hg,hw,hM,hb⟩ :=
    h₃ h hδ hη hvis hΛ₀ hΛ hlow hflat hd' he' hz' hsm
  refine ⟨fun i j => M (i+1) (j+1),fun i j => L (i+1) (j+1),
    fun i j => b (i+1) (j+1),fun i j => W (i+1) (j+1),fun i j => w (i+1) (j+1),
    ?_,?_,?_,?_,?_,?_⟩
  · intro i hi x l
    dsimp only
    rw [show i+l+1+1 = i+1+l+1 by omega]
    exact hr i hi x l
  · exact ⟨fun i hi x => hx.first _ (by omega) x,
      fun i j hj hi x => hx.next _ _ (by omega) (by omega) x,
      fun i hi => hx.start _ (by omega),
      fun i j hj hi => hx.step _ _ (by omega) (by omega)⟩
  · intro j hj i hi x
    simpa only [Nat.succ_sub_succ_eq_sub] using hg (j+1) (by omega) (i+1) (by omega) x
  · intro j hj i hi
    simpa only [Nat.succ_sub_succ_eq_sub] using hw (j+1) (by omega) (i+1) (by omega)
  · intro j hj i hi a
    simpa only [Nat.succ_sub_succ_eq_sub] using hM (j+1) (by omega) (i+1) (by omega) a
  intro j hj i hi
  simpa only [Nat.succ_sub_succ_eq_sub] using hb (j+1) (by omega) (i+1) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
