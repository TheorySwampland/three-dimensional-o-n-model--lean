module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Opening
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Schatten
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start.Choice

/-! The initial pair estimates at the marks of the joint stop, with the exact starting
law and the mass loss of the selected family of tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Report Ladder Endpoint
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {β : ℝ} {s w A c v δ price cost : ℝ} {R L J K m : ℕ}

/-- The estimate at the first report. -/
def Seed (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (s w A c : ℝ)
    (R L J : ℕ) (price cost : ℝ) : Prop :=
  let S := slab s w R
  ∃ ζ : ℕ → SpinConfiguration N → ℝ, (∀ r, Measurable (ζ r)) ∧
    (∀ r σ, ζ r σ = 0 ∨ ζ r σ = 1) ∧
    (∑ r ∈ Icc L J, ∫ σ, (1 - ζ r σ) ∂ν.toMeasure) ≤ price ∧
    ∀ g g₀ : SpinConfiguration N → ℝ, Measurable g → Measurable g₀ →
      (∀ σ, 0 ≤ g σ ∧ g σ ≤ g₀ σ ∧ g₀ σ ≤ 1) →
      1 - ∫ σ, g σ ∂ν.toMeasure ≤ cost →
      (∀ r, L ≤ r → r ≤ J → ∀ σ, g₀ σ ≤ 2 * ζ r σ) →
      ∀ (K m : ℕ) (site : Fin K → ↥S) (v : ℝ), 0 < v → w^c / v ≤ 1/2 →
        (∀ r, L ≤ r → r ≤ J → (r:ℝ) ^ (-0.03 : ℝ) ≤ v) →
        ∀ (U : Option (Set ↥S)) (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → Within U t u R →
          Schatten.norm 4 (markedMatrix U U (pairMatrix (J := J) site m A L R
            (fun x => (x.val 0).toNat) v fun _ => startTable i j ν R S g₀ g)) ^ (1/2 : ℝ) ≤
              (U.elim 2 fun _ => 0) + 4 * (w^c / v) * u^c + 4 * (1/2)^L * u ^ (1/16 : ℝ)

theorem seed (h : Setting β ν i j) (ht : TerminalStart i j ν) :
    ∃ c > (0:ℝ), ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ A₀ : ℝ, ∀ A ≥ A₀, ∃ κ₀ > 0,
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ β' > (0:ℝ), ∃ η₁ > 0, ∀ b > (0:ℝ),
        ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
          Late i j ν η C₀ fun R => ∀ s : ℝ, 0 < s → s ≤ 1 →
            Seed i j ν s ((n:ℝ)^(-a)) A c R (firstOrder κ n) (lastOrder A R)
              (Real.exp (-((n:ℝ)^κ)^β')) (Real.exp (-((n:ℝ)^κ)^b)) :=
  first_norm_with_loss h (Cumulant.Start.cumulant_start h) (Cumulant.Count.cumulant_low h) ht

/-- The gain for a marked starting block. -/
def startGain (L : ℕ) (w c v : ℝ) : ℝ :=
  4 * (w^c / v) * (4:ℝ)^c + 4 * (1/2)^L * 4^(1/16 : ℝ)

theorem price_le (I : Mark R) (hδ : 0 < δ) (hc : δ ≤ c) (hδ' : δ ≤ 1/16)
    (hw : 0 ≤ w) (hv : 0 < v) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 4 * I.size) (L : ℕ) :
    4 * (w^c / v) * u^c + 4 * (1/2)^L * u^(1/16 : ℝ) ≤ startGain L w c v * I.size^δ := by
  have h₁ (d : ℝ) (hd : δ ≤ d) : u^d ≤ 4^d * I.size^δ := by
    refine (Real.rpow_le_rpow hu hu' (hδ.le.trans hd)).trans ?_
    rw [Real.mul_rpow (by norm_num) I.size_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge I.size_pos I.size_le hd)
      (by positivity)
  rw [startGain,add_mul,mul_assoc _ ((4:ℝ)^c),mul_assoc _ ((4:ℝ)^(1/16:ℝ))]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ c hc) (by positivity))
    (mul_le_mul_of_nonneg_left (h₁ _ hδ') (by positivity))

/-- The initial bounds in the form applied to the diagonal of each halted matrix. -/
def Warm {V Ω : Type} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Walk μ K) (Q : V → Ω → ℝ) (site : Fin K → V) (H : V → ℕ)
    (m J L R : ℕ) (A v δ d : ℝ) (label : Mark R → Option (Set V)) : Prop :=
  ∀ ξ (U : Mark R),
    Schatten.norm 4 (Schatten.frozen (Report.final (J := J))
      (labelWeight site m A L R H v (label U)) Report.table (fun k => T.pairTable Q k ξ) 0) ^
        (1/2 : ℝ) ≤ (U.elim 2 fun _ => 0) + d * U.size^δ

variable {P : Protocol ↥(slab s w R) K} {I : Type} {φ : RealTest}

/-- Choose one kept event with all the initial estimates and both bounded blocks. -/
theorem Seed.opening [Fintype I] (hs : Seed i j ν s w A c R L J price cost)
    {𝒯 : Test i j ν R L J A P I} {d e : ℝ}
    (hc : Cover 𝒯 d e) (h : Setting β ν i j) (hφ : IsWindow φ) (hR : 0 < R)
    {M : ℝ} (hM : 0 < M)
    (hcost : 2 * N * Real.exp (-(M/(2*N))) + 2 * (e + price) ≤ cost)
    (hq : Signal (signal i j (slab s w R))) (hδ : 0 < δ) (hδc : δ ≤ c) (hδ' : δ ≤ 1/16)
    (hw : 0 ≤ w) (hv : 0 < v) (hvc : w^c / v ≤ 1/2)
    (hvr : ∀ r, L ≤ r → r ≤ J → (r:ℝ)^(-0.03:ℝ) ≤ v) (m : ℕ) :
    ∃ (g : ℕ → Record K → SpinConfiguration N → ℝ)
      (hg : Keeping P (signal i j _) 𝒯.pass g),
      (∀ b ξ σ, g K ξ σ = 1 → |blocks φ i j R b σ| ≤ M * variance φ i ν R) ∧
      (P.total (signal i j _) ν.toMeasure fun ξ σ => 1 - g K ξ σ) ≤ cost ∧
      Warm (hg.walk (hq.regular ν.toMeasure)) (scaled i j ν R _) P.site
        (fun x => (x.val 0).toNat) m J L R A v δ (startGain L w c v) (Mark.label s w) := by
  obtain ⟨ζ,hζ,hζ',hζs,hseed⟩ := hs
  obtain ⟨g,hg,hgζ,hb,hg'⟩ := hc.keep h hφ hR hM hζ hζ' hζs
  let hreg := hq.regular ν.toMeasure
  refine ⟨g,hg,hb,hg'.trans hcost,fun ξ U => ?_⟩
  obtain ⟨t,u,hu,hu',hu₀,hU⟩ := U.within hR s w
  have h₁ := hseed _ _ (density_measurable hg hreg hq ξ) (hg.measurable 0 ξ)
    (density_range hg hreg ξ) ((loss_eq hg hreg ξ).trans_le (hg'.trans hcost))
    (fun r hr hr' => hgζ r hr hr' ξ) K m P.site v hv hvc hvr _ t u hu hu' hU
  rw [start_frozen hg hreg]
  rw [add_assoc] at h₁
  have h₂ : (U.label s w).elim (2:ℝ) (fun _ => 0) = U.elim 2 fun _ => 0 := by cases U <;> rfl
  rw [h₂] at h₁
  exact h₁.trans (add_le_add le_rfl (price_le U hδ hδc hδ' hw hv
    (le_trans (by positivity) hu) hu₀ L))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
