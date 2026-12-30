module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.After
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Decay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Every recorded kernel has the required weighted response in each
moment, independently of the input used to construct that kernel. -/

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

variable {I : Type} [Fintype I]

theorem columns {ν : ProbabilityMeasure Ω}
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
        Couple.Expansion (q := fun i => q (i+1)) (n := n) (fun i => h.homogeneous (i+1))
          (fun i => (h.reported (i+1)).entries_pos) (fun i hi => h.push (i+1) (by omega))
          (fun i => Λ (i+1)) M L Z b W →
        ∀ j ≤ n, ∀ i < j, ∀ y : I, Bound (q (j+1)) k d (D*ρ^(j-i)) (L i j (Pi.single y 1)) := by
  obtain ⟨δ₀,hδ₀,hdec⟩ := Stage.recorded_decay (I := I) hν hH hp
  refine ⟨δ₀,hδ₀,fun m {C} hC k hk κ hκ => ?_⟩
  obtain ⟨d,hd,D,hD,ρ,hρ,hdec⟩ := hdec m hC k hk κ hκ
  have hρ₀ := hρ.1
  refine ⟨d,hd,D/ρ,by positivity,ρ,hρ,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη Λ hΛ hU hflat M L b W Z hr hx j hj i hi y
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from hi)
  have he : j = i+l+1 := by omega
  clear hl
  subst j
  have hw := hdec h hδ hη hΛ hU hflat hr hx i l hj y
  have heq : D/ρ*ρ^(i+l+1-i) = D*ρ^l := by
    rw [show i+l+1-i = l+1 by omega,pow_succ]
    field_simp
  rw [heq]
  exact ⟨_,hw,(canon_hasSum _ _ hd (by omega) hw).tsum_eq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
