module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A coarse bound for a tower and for the first advance of each
template. No repeated increase of the source moment is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Real (exp)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin
open Chain.Scale.Report.Gain.Carrier.Feedback
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (one combine extent power width_extent width_combine)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical ENNReal

local notation "Ω" => SpinConfiguration 2

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    {m s n : ℕ} {K : Channel (width m) B} {c : Law B}
    {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)}
    {q : ℕ → Letters B} {κ δ C η : ℝ} {U : ℕ → E → Ω → ℝ} {π : ℕ → (Ω → ℝ) → E}
    {𝒱 : ℕ → Set (Ω → B → ℝ)} (h : Stage ν m s n K c β ℓ P q κ δ C η U π 𝒱)

/-- The cost of free transport and of the injection of a low vector. -/
structure Budget (Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)) (k : ℕ) (d S D : ℝ) : Prop where
  pass : ∀ {a j : ℕ}, a ≤ j → j ≤ n+1 → ∀ {X : Hilbert (q a)} {T : ℝ},
    Bound (q a) (2*k) d T X →
    Bound (q j) k d (S*((width m:ℝ)^(3*(j-a))*T)) (h.run Λ a X 0 j)
  launch : ∀ i < n+1, ∀ x : E,
    Bound (q (i+1)) (2*k) d (D*‖x‖) (h.next i (Λ i x))

theorem budget {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {m : ℕ}, 1 ≤ m → ∀ {C : ℝ}, 0 < C →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d₀ > (0:ℝ), ∃ S > (0:ℝ), ∃ D > (0:ℝ),
    ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
      {s n : ℕ} {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B}
      {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {U : ℕ → E → Ω → ℝ} {π : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η U π 𝒱), δ ≤ δ₀ →
      2*((width m:ℝ)^3*H*η) ≤ 1 → (∀ a t : ℕ, a+t < n+1 → ∀ i ≥ 4, Tree.Visits ν (q a).toMeasure id
        (power (Terminal.rule h.interior) t) i δ) →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, Λ 0 = 0 → (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν
        (Λ (i+1) x) (spread (grid (width (ℓ i)) m) (U i x)) fun _ _ => 0) →
      (∀ i < n, ∀ x, U i x ∈ Even ν) → (∀ g b, c.mass (β g b) = c.mass b) →
      ∀ d, 0 < d → d ≤ d₀ → Budget h Λ k d S D := by
  obtain ⟨δ₁,hδ₁,htransport⟩ := transport hν
  obtain ⟨δ₂,hδ₂,hkernel⟩ := Stage.kernel_uniform (E := E) hν hH hp
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun {m} hm {C} hC k hk κ hκ => ?_⟩
  obtain ⟨d₁,hd₁,S,hS,htransport⟩ := htransport k hk
  obtain ⟨d₂,hd₂,D,hD,ρ,_,hkernel⟩ := hkernel m hC (2*k) (by omega) κ hκ
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,S+1,by positivity,D,hD,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η U π 𝒱 h hδ hη hvis Λ hΛ₀ hΛ hU hflat d hd hd₀
  refine ⟨?_,?_⟩
  · intro a j haj hj X T hX
    have hT := hX.nonneg
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le haj
    rw [Nat.add_sub_cancel_left]
    cases l with
    | zero =>
      rw [Nat.add_zero,h.run_start,mul_zero,pow_zero,one_mul]
      exact hX.mono (by omega) le_rfl (le_mul_of_one_le_left hT (by linarith only [hS]))
    | succ t =>
      obtain ⟨f,hf,rfl⟩ := hX
      obtain ⟨w,hw,hw'⟩ := htransport (q := fun i => q (a+i)) (t := t) h.interior
        (fun i => h.homogeneous (a+i)) (fun i => (h.reported (a+i)).entries_pos)
        (fun i hi => h.push (a+i) (by omega)) (hδ.trans (min_le_left _ _))
        (hvis a t (by omega)) hd hf
      refine ⟨w,hw.mono le_rfl ?_ ?_,?_⟩
      · refine le_min (hd₀.trans (min_le_left _ _)) ?_
        have hW : (2:ℝ) ≤ width m := Nat.ofNat_le_cast.mpr (by unfold width; omega)
        have h₁ := one_le_pow₀ (n := t) (show (1:ℝ) ≤ width m by linarith only [hW])
        rw [pow_succ]
        have h₂ : (2:ℝ) ≤ (width m:ℝ)^t*width m :=
          hW.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h₁)
        linarith only [mul_le_mul_of_nonneg_left h₂ hd.le]
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
      · rw [hw']
        exact (h.run_tower (Λ := Λ) (a := a) (k := t+1) hj _ fun _ _ => rfl).symm
  · intro i hi x
    cases i with
    | zero =>
      rw [hΛ₀,LinearMap.zero_apply,map_zero]
      have hz := canon_zero_decays (h.reported 1).entries_pos (2*(2*k)) d
      exact ⟨_,hz.mono le_rfl le_rfl (by positivity),(canon_hasSum _ _ hd (by omega) hz).tsum_eq⟩
    | succ i =>
      obtain ⟨b,hb,_,hdecay⟩ := hkernel h (hδ.trans (min_le_right _ _)) hη hΛ hU hflat
        (show i < n by omega) x
      have hw := (hdecay 0 (by omega)).1
      rw [pow_zero,mul_one,Nat.add_zero] at hw
      exact (first h (i := i+1) (by omega) hd₂ x hb hw).mono le_rfl
        (hd₀.trans (min_le_right _ _)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
