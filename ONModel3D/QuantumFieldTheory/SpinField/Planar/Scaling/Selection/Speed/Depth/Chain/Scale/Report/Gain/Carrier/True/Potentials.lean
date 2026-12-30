module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Masked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative.Source
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! True potentials of the physical letter laws with one exponential
budget. The input on the spins alone is a common bound of the centred
averaged readings in free boxes along the scales of the chain. One
potential serves all moments. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Critical Filter Function MeasureTheory NonGaussian Reference Stress
open Meet.Reading (Hilbert)
open Meet.Restart
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

theorem supported_level {ν : ProbabilityMeasure Ω} {K L : ℕ} {G : Fin 3 → Ω → ℝ}
    (h : ∀ j, Supported (K*(2*L+1)) (G j)) : Supported ((K+1)*(2*L+1)) (level ν L G) := by
  have hj (j : Fin 3) : Supported ((K+1)*(2*L+1)) fun σ =>
      G j (StatisticalMechanics.shift (jump (2*L+1) j) σ) := by
    obtain ⟨B,hB⟩ := (h j).bounded
    refine ⟨(h j).measurable.comp (StatisticalMechanics.continuous_shift _).measurable,
      ⟨B,fun σ => hB _⟩,fun σ τ hx => (h j).depends fun x hh => hx _ ?_⟩
    have hb := (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp hh
    refine (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => ?_
    have h₁ := hb i
    have h₂ : 0 ≤ jump (2*L+1) j i ∧ jump (2*L+1) j i ≤ 2*L+1 := by
      by_cases hi : i = j
      · subst i
        simp only [jump,Pi.single_eq_same]
        push_cast
        omega
      · simp only [jump,Pi.single_eq_of_ne hi]
        omega
    rw [Pi.add_apply]
    push_cast at h₁ ⊢
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  have h₀ (j : Fin 3) := (h j).mono (show K*(2*L+1) ≤ (K+1)*(2*L+1) by
    exact Nat.mul_le_mul_right _ (Nat.le_succ K))
  refine (Supported.sum Finset.univ fun j _ => (hj j).sub (h₀ j)).add
    ⟨measurable_const,⟨|∫ τ, reading L τ ∂ν.toMeasure|,fun _ => le_rfl⟩,fun _ _ _ => rfl⟩

/-- The limit of the corner combinations less the subtracted function. -/
@[expose] def truth {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {L : ℕ}
    {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Recovery.Letter.Sensor A 0 L} {κ δ : ℝ}
    (h : Reported ν p P κ δ) (G : Fin 3 → Ω → ℝ) : Hilbert p :=
  limUnder atTop fun R => h.vector (rung P (level ν L G) R)

theorem report_potential {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∃ G : ℕ → Fin 3 → Ω → ℝ, (∀ L, 1 ≤ L → ∀ j, Supported (9*(2*L+1)) (G L j)) ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ (B : ℕ → ℝ) (k : ℕ), 0 < k → ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {L : ℕ} {p : Letters A} {P : Recovery.Letter.Sensor A 0 L} {δ : ℝ} (h : Reported ν p P κ δ),
        δ ≤ δ₀ → 1 ≤ L → (∀ k, 1 ≤ k → (∫ σ, |reading L σ - ∫ τ, reading L τ ∂ν.toMeasure|^k
          ∂ν.toMeasure) ≤ B k) →
        Tendsto (fun R => h.vector (rung P (level ν L (G L)) R)) atTop (𝓝 (truth h (G L))) ∧
        Decays p (2*k) d₀ D₀ (canon h.entries_pos (truth h (G L))) ∧
        ∀ hh : Homogeneous p, Potential hh (canon h.entries_pos (truth h (G L))) := by
  obtain ⟨δ₁,hδ₁,G,hG,hmom⟩ := rung_moment hν
  obtain ⟨δ₂,hδ₂,hbud⟩ := budget hν
  obtain ⟨δ₃,hδ₃,hgau⟩ := gauge hν
  obtain ⟨δ₄,hδ₄,hcl⟩ := climb hν
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄),lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),G,hG,?_⟩
  intro κ hκ hκ' B k hk
  have hdata (k : ℕ) (hk : 0 < k) : ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {L : ℕ} {p : Letters A} {P : Recovery.Letter.Sensor A 0 L} {δ : ℝ} (h : Reported ν p P κ δ)
        {V : Hilbert p}, δ ≤ δ₁ → δ ≤ δ₂ → 1 ≤ L →
        (∀ k, 1 ≤ k → (∫ σ, |reading L σ - ∫ τ, reading L τ ∂ν.toMeasure|^k ∂ν.toMeasure) ≤ B k) →
        Tendsto (fun R => h.vector (rung P (level ν L (G L)) R)) atTop (𝓝 V) →
        Decays p (2*k) d₀ D₀ (canon h.entries_pos V) := by
    obtain ⟨M,hM,h₁⟩ := hmom κ hκ hκ' (4*k) (by omega) (B (4*k))
    obtain ⟨d₀,hd₀,D₀,hD₀,h₂⟩ := hbud κ hκ hκ' k hk 10 M hM
    refine ⟨d₀,hd₀,D₀,hD₀,?_⟩
    intro A _ _ _ _ L p P δ h V e₁ e₂ hL hB ht
    exact h₂ h e₂ (supported_centered (supported_level (hG L hL))) ht
      (h₁ h e₁ hL (hB (4*k) (by omega)))
  obtain ⟨d₀,hd₀,D₀,hD₀,h₁⟩ := hdata k hk
  obtain ⟨d₁,hd₁,D₁,_,h₂⟩ := hdata 1 one_pos
  refine ⟨d₀,hd₀,D₀,hD₀,?_⟩
  intro A _ _ _ _ L p P δ h hδ hL hB
  obtain ⟨e₁,e₂⟩ := le_min_iff.mp hδ
  obtain ⟨e₃,e₄⟩ := le_min_iff.mp e₂
  obtain ⟨e₁,e₂⟩ := le_min_iff.mp e₁
  have hV : Tendsto (fun R => h.vector (rung P (level ν L (G L)) R)) atTop (𝓝 (truth h (G L))) :=
    tendsto_nhds_limUnder ((hcl κ hκ hκ').1 h e₄
      (supported_centered (supported_level (hG L hL))))
  refine ⟨hV,h₁ h e₁ e₂ hL hB hV,fun hh => ?_⟩
  exact hgau h e₃ hh _ (hG L hL) hd₁ hV (h₂ h e₁ e₂ hL hB hV)

/-- Along the scales of a chain the centred averaged readings have common
moments in free boxes. -/
@[expose] def Steady (ν : ProbabilityMeasure Ω) (b L : ℕ) : Prop :=
  ∀ k : ℕ, ∃ C, ∀ j, let m := Chain.radius b L j
    (∫ σ, |reading m σ - ∫ τ, reading m τ ∂ν.toMeasure|^k ∂(StatisticalMechanics.volumeLaw betaChi
      (box (128*(2*m+1))) 0 (Stress.Fixed.exterior 0)).toMeasure) ≤ C

theorem potentials {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    {S : LatticeFamily} (hS : IsRawField S) : ∃ ε₀ > (0:ℝ),
    ∀ {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
      {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain} {ε d δ τ freq z t : ℝ}
      {g : J → RealTest} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
      (_ : Rule hν hS h hψ freq δ τ g m z t), ε ≤ ε₀ → 0 < m → ∀ L, Steady ν m L →
      ∃ F : ∀ _ r : ℕ, Word (A × Tag.Bits) r → ℝ,
        (∀ᶠ n in atTop, Potential (homogeneous hν hS h hψ freq g m z t L n) (F n)) ∧
        ∀ k : ℕ, 0 < k → ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ), ∀ᶠ n in atTop,
          Decays (letters hν S h ψ freq g m z t L n) (2*k) d₀ D₀ (F n) := by
  obtain ⟨ε₀,hε₀,G,_,hrep⟩ := report_potential hν
  obtain ⟨C,hC,hprior⟩ := prior_moment hν
  refine ⟨ε₀,hε₀,?_⟩
  intro A J _ _ _ _ q₀ r m ψ f R e ε d δ τ freq z t g h hψ u hε hm L hz
  obtain ⟨κ,hκ,hκ',hread⟩ := reported u hm L
  choose Z hZ using hz
  let P (n : ℕ) := masked hν hS h hψ (accepted ν g m z t L) freq g m z t L n
  let F (n : ℕ) : ∀ r, Word (A × Tag.Bits) r → ℝ :=
    if hr : Reported ν (letters hν S h ψ freq g m z t L n) (P n) κ ε then
      canon hr.entries_pos (truth hr (G (Chain.radius m L n))) else fun _ _ => 0
  have hlate : ∀ᶠ n in atTop, Reported ν (letters hν S h ψ freq g m z t L n) (P n) κ ε ∧
      1 ≤ Chain.radius m L n := hread.and ((radius_top hm L).eventually (eventually_ge_atTop 1))
  have hB (n k : ℕ) (hk : 1 ≤ k) : (∫ σ, |reading (Chain.radius m L n) σ -
      ∫ τ, reading (Chain.radius m L n) τ ∂ν.toMeasure|^k ∂ν.toMeasure) ≤ C*Z k :=
    (hprior _ k _ (by omega)).trans (mul_le_mul_of_nonneg_left (hZ k n) hC.le)
  have hne : Nonempty (A × Tag.Bits) := ⟨((P 0).read (Stress.Fixed.exterior 0) 0).nonempty.some⟩
  refine ⟨F,?_,fun k hk => ?_⟩
  · obtain ⟨d₀,_,D₀,_,h₁⟩ := hrep κ hκ hκ' (fun k => C*Z k) 1 one_pos
    filter_upwards [hlate] with n hn
    have h₂ := (h₁ hn.1 hε hn.2 (hB n)).2.2 (homogeneous hν hS h hψ freq g m z t L n)
    have hF : F n = canon hn.1.entries_pos (truth hn.1 (G (Chain.radius m L n))) := dite_eq_left hn.1
    rwa [hF]
  · obtain ⟨d₀,hd₀,D₀,hD₀,h₁⟩ := hrep κ hκ hκ' (fun k => C*Z k) k hk
    refine ⟨d₀,hd₀,D₀,hD₀,?_⟩
    filter_upwards [hlate] with n hn
    have hF : F n = canon hn.1.entries_pos (truth hn.1 (G (Chain.radius m L n))) := dite_eq_left hn.1
    rw [hF]
    exact (h₁ hn.1 hε hn.2 (hB n)).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
