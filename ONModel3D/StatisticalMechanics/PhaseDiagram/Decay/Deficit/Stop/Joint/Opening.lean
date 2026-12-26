module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Apply
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Tail

/-! At time zero the walk has two densities. The smaller one defines the centers and the
larger one pays for all the initial pairs. See positive/controller.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Report Ladder Endpoint
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Classical

variable {V Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {pass : I → Record K → Ω → ℝ}
  {g : ℕ → Record K → Ω → ℝ} (h : Keeping P q pass g) (hq : Regular q μ)

theorem density_measurable (hq' : Signal q) (ξ : Record K) : Measurable ((h.walk hq).density 0 ξ) := by
  change Measurable fun ω => (∑ η ∈ block 0 ξ, P.like q K η ω * g K η ω) / (#(block 0 ξ) : ℝ)
  exact (measurable_fun_sum _ fun η _ => (Screen.like_measurable hq' K η).mul
    (h.measurable K η)).div_const _

theorem density_range (ξ : Record K) (ω : Ω) :
    0 ≤ (h.walk hq).density 0 ξ ω ∧ (h.walk hq).density 0 ξ ω ≤ g 0 ξ ω ∧ g 0 ξ ω ≤ 1 := by
  have hw := (h.walk hq).density_le 0 ξ ω
  change _ ≤ P.like q 0 ξ ω * g (min 0 K) ξ ω at hw
  rw [P.like_zero,one_mul,Nat.zero_min] at hw
  exact ⟨(h.walk hq).density_nonneg _ _ _,hw,(indicator_mem (h.indicator 0) ξ ω).2⟩

theorem loss_eq (ξ : Record K) :
    1 - ∫ ω, (h.walk hq).density 0 ξ ω ∂μ = P.total q μ (fun η ω => 1 - g K η ω) := by
  change 1 - (h.walk hq).mass 0 ξ = _
  rw [walk_start h hq]
  linarith [keep_total_add h hq]

section Model

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R J L : ℕ} {s w A c v : ℝ} {S : Finset Site} {P : Protocol ↥S K}
  {pass : I → Record K → SpinConfiguration N → ℝ} {g : ℕ → Record K → SpinConfiguration N → ℝ}
  (h : Keeping P (signal i j S) pass g) (hq : Regular (signal i j S) ν.toMeasure)

/-- The starting table, before any reports. -/
theorem start_eq (R : ℕ) (ξ : Record K) (a b : Walk.Entry ↥S) :
    (h.walk hq).pairTable (scaled i j ν R S) 0 ξ a b =
      startTable i j ν R S (g 0 ξ) ((h.walk hq).density 0 ξ) a.1 a.2 b.1 b.2 := by
  have h₁ : (h.walk hq).shadow 0 ξ = g 0 ξ := by
    funext σ
    change P.like (signal i j S) 0 ξ σ * g (min 0 K) ξ σ = _
    rw [P.like_zero,one_mul,Nat.zero_min]
  rw [Walk.pairTable,Walk.wide,h₁]
  rfl

/-- The matrix at time zero is the same for the two ways of attaching endpoints. -/
theorem start_frozen (J m : ℕ) (A : ℝ) (L R : ℕ) (v : ℝ) (U : Option (Set ↥S))
    (ξ : Record K) :
    Schatten.frozen (Report.final (J := J))
        (labelWeight P.site m A L R (fun x => (x.val 0).toNat) v U) Report.table
        (fun k => (h.walk hq).pairTable (scaled i j ν R S) k ξ) 0 =
      markedMatrix U U (pairMatrix (J := J) P.site m A L R (fun x => (x.val 0).toNat) v
        fun _ => startTable i j ν R S (g 0 ξ) ((h.walk hq).density 0 ξ)) := by
  have h₁ := marked_frozen (J := J) (site := P.site) (m := m) (A := A) (L := L) (T := R)
    (fun x => (x.val 0).toNat) v U
    (fun _ => (h.walk hq).pairTable (scaled i j ν R S) 0 ξ)
  simp only [start_eq h hq] at h₁
  rw [h₁]
  ext a b
  simp only [Schatten.frozen,Matrix.of_apply,Nat.zero_min]

variable {β : ℝ} {φ : RealTest}

theorem bounded_measurable (hφ : IsWindow φ) (hR : 0 < R) (M : ℝ) :
    Measurable (fun σ => if ∀ b, |blocks φ i j R b σ| ≤ M * variance φ i ν R then (1:ℝ)
      else 0) := by
  have hm : MeasurableSet {σ | ∀ b, |blocks φ i j R b σ| ≤ M * variance φ i ν R} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun b => measurableSet_le (tame_blocks hφ.compact hR b).1.abs
      measurable_const
  exact Measurable.ite hm measurable_const measurable_const

/-- The same kept event works for the starting tests, all segment tests and both blocks. -/
theorem Cover.keep [Fintype I] {𝒯 : Test i j ν R L J A P I} {d e₁ e₂ : ℝ}
    (hc : Cover 𝒯 d e₁) (hs : Setting β ν i j) (hφ : IsWindow φ) (hR : 0 < R)
    {M : ℝ} (hM : 0 < M) {ζ : ℕ → SpinConfiguration N → ℝ} (hζ : ∀ r, Measurable (ζ r))
    (hζ' : ∀ r σ, ζ r σ = 0 ∨ ζ r σ = 1)
    (hζs : (∑ r ∈ Icc L J, ∫ σ, (1 - ζ r σ) ∂ν.toMeasure) ≤ e₂) :
    ∃ g : ℕ → Record K → SpinConfiguration N → ℝ, Keeping P (signal i j S) 𝒯.pass g ∧
      (∀ r, L ≤ r → r ≤ J → ∀ ξ σ, g 0 ξ σ ≤ 2 * ζ r σ) ∧
      (∀ b ξ σ, g K ξ σ = 1 → |blocks φ i j R b σ| ≤ M * variance φ i ν R) ∧
      (P.total (signal i j S) ν.toMeasure fun ξ σ => 1 - g K ξ σ) ≤
        2 * N * Real.exp (-(M/(2*N))) + 2 * (e₁ + e₂) := by
  have hN : 2 ≤ N.val := by have := hs.lower; omega
  let G (σ : SpinConfiguration N) := if ∀ b, |blocks φ i j R b σ| ≤ M * variance φ i ν R then
    (1:ℝ) else 0
  have hi (σ) : G σ = 0 ∨ G σ = 1 := by unfold G; split_ifs <;> simp
  obtain ⟨g,hg,hgζ,hG,hcost⟩ := exists_event (P := P) (signal_amp hN hs.ne S)
    𝒯.indicator (test_measurable 𝒯) (Icc L J) hζ' hζ hi (bounded_measurable hφ hR M)
    (Source.block_tail hs hφ hR hM) hc.loss hζs
  refine ⟨g,hg,fun r hr hr' => hgζ r (mem_Icc.mpr ⟨hr,hr'⟩) 0,fun b ξ σ h' => ?_,hcost⟩
  have h₁ : 1 ≤ G σ := h'.symm.trans_le (hG K ξ σ)
  unfold G at h₁
  split_ifs at h₁ with h₂
  · exact h₂ b
  · norm_num at h₁

end Model

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
