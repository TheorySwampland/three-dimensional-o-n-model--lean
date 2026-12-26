module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Frame
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Shelf
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Growth

/-! The center after one report can also be used in its parent cell. The density
selecting that child has at least one eighth of the parent mass, so the same static
estimate covers a report at which a new subinterval must start. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory Report

variable {N : ℕ+} {S : Finset Site} {K : ℕ} {P : Protocol ↥S K}
  {q : ↥S → SpinConfiguration N → ℝ} {μ : Measure (SpinConfiguration N)}
  [IsProbabilityMeasure μ] {G ζ : Record K → SpinConfiguration N → ℝ}
  {k l : ℕ} {ξ : Record K}

/-- Center of the kept law at a node of the report tree. -/
def center (P : Protocol ↥S K) (q : ↥S → SpinConfiguration N → ℝ)
    (μ : Measure (SpinConfiguration N)) (G : Record K → SpinConfiguration N → ℝ)
    (k : ℕ) (ξ : Record K) : (SpinConfiguration N → ℝ) → ℝ :=
  denseMean P q μ k ξ (P.ahead q k G ξ)

omit [IsProbabilityMeasure μ] in
theorem center_known (P : Protocol ↥S K) (q : ↥S → SpinConfiguration N → ℝ)
    (μ : Measure (SpinConfiguration N)) (G : Record K → SpinConfiguration N → ℝ)
    (k : ℕ) : Known k (center P q μ G k) := by
  intro ξ η hs
  have h : P.ahead q k G ξ = P.ahead q k G η :=
    funext fun ω => Screen.known_ahead P q G ω _ _ hs
  funext F
  simp only [center,denseMean,h,P.known_cond ξ η hs]

/-- Restrict the final weight to a cell at time `l`. -/
def only (G : Record K → SpinConfiguration N → ℝ) (l : ℕ) (ξ η : Record K) :=
  if η ∈ block l ξ then G η else fun _ => 0

theorem cond_only (hr : Regular q μ) (hl : k ≤ l) (ξ : Record K)
    (G : Record K → SpinConfiguration N → ℝ) (F : SpinConfiguration N → ℝ) :
    P.cond q μ k (fun η ω => only G l ξ η ω * F ω) ξ =
      P.cond q μ l (fun η ω => G η ω * F ω) ξ *
        ((P.tree hr).mass l ξ / (P.tree hr).mass k ξ) := by
  have hs : block l ξ ⊆ block k ξ := fun η h => mem_block.mpr ((mem_block.mp h).mono hl)
  have he : ∑ η ∈ block k ξ, ∫ ω, only G l ξ η ω * F ω * P.like q K η ω ∂μ =
      ∑ η ∈ block l ξ, ∫ ω, G η ω * F ω * P.like q K η ω ∂μ := by
    rw [← sum_subset hs]
    · exact sum_congr rfl fun η h => by rw [only,ite_eq_left h]
    intro η _ h
    simp [only,h]
  have h (s) : (P.tree hr).mass s ξ = (∑ η ∈ block s ξ, P.mass q μ K η) / 2^K := by
    simp only [P.tree_mass,Protocol.law_one,sum_div]
  rw [P.cond_eq,P.cond_eq,he,h,h]
  have h₀ := (P.sum_mass_pos hr k ξ).ne'
  have h₁ := (P.sum_mass_pos hr l ξ).ne'
  field_simp

theorem cond_ahead_fixed (hr : Regular q μ)
    (hg : ∀ η ω, G η ω = 0 ∨ G η ω = 1) (hm : ∀ η, Measurable (G η))
    (k : ℕ) (ξ : Record K) {F : SpinConfiguration N → ℝ} (hF : Ladder.Walk.Tame μ F) :
    P.cond q μ k (fun _ ω => P.ahead q k G ξ ω * F ω) ξ =
      P.cond q μ k (fun η ω => G η ω * F ω) ξ := by
  have hi (η) := indicator_integrable (μ := μ) hg hm η
  have ha (η) : Integrable (P.ahead q k G η) μ :=
    Integrable.of_bound (Screen.ahead_measurable hr (fun η => (hi η).aestronglyMeasurable) k η) 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (Screen.ahead_nonneg hr fun η => (indicator_mem hg η ω).1)]
        exact Screen.ahead_le_one hr fun η => (indicator_mem hg η ω).2)
  rw [← Screen.cond_ahead (Ψ := fun _ => F) hr (fun ω => known_const _) (fun η => hF.integrable (hi η))
    fun η => hF.integrable (ha η)]
  exact Protocol.cond_congr fun η hη ω => congrArg (· * F ω)
    (Screen.known_ahead P q G ω _ _ (mem_block.mp hη))

theorem center_eq (hr : Regular q μ)
    (hg : ∀ η ω, G η ω = 0 ∨ G η ω = 1) (hm : ∀ η, Measurable (G η))
    (k : ℕ) (ξ : Record K) {F : SpinConfiguration N → ℝ} (hF : Ladder.Walk.Tame μ F) :
    center P q μ G k ξ F = P.kept q μ G k (fun _ => F) ξ := by
  have h := cond_ahead_fixed (P := P) hr hg hm k ξ (Ladder.Walk.Tame.const 1)
  simp only [mul_one] at h
  rw [center,denseMean,cond_ahead_fixed hr hg hm k ξ hF,h,Protocol.kept]

theorem parent_density (hq : Signal q) (hr : Regular q μ)
    (hg : ∀ η ω, G η ω = 0 ∨ G η ω = 1) (hm : ∀ η, Measurable (G η))
    (hz : ∀ η ω, ζ η ω = 0 ∨ ζ η ω = 1) (hm' : ∀ η, Measurable (ζ η))
    (hle : ∀ η ω, G η ω ≤ ζ η ω) (hl : k ≤ l) (hl' : l ≤ k+1)
    (hπ : 1/2 ≤ P.cond q μ l G ξ) :
    ∃ h, Density P q μ k ξ ζ h ∧
      ∀ F, Ladder.Walk.Tame μ F → denseMean P q μ k ξ h F = center P q μ G l ξ F := by
  let H := only G l ξ
  have hh (η ω) : H η ω = 0 ∨ H η ω = 1 := by
    unfold H only
    split_ifs
    · exact hg η ω
    exact .inl rfl
  have hhm (η) : Measurable (H η) := by
    unfold H only
    split_ifs
    · exact hm η
    exact measurable_const
  have hhz (η ω) : H η ω ≤ ζ η ω := by
    unfold H only
    split_ifs
    · exact hle η ω
    exact (indicator_mem hz η ω).1
  let t := (P.tree hr).mass l ξ / (P.tree hr).mass k ξ
  have ht : 1/4 ≤ t := by
    rcases hl.eq_or_lt with rfl | hl
    · unfold t
      rw [div_self ((P.tree hr).mass_pos k ξ).ne']
      norm_num
    have he : l = k+1 := by omega
    unfold t
    rw [he,le_div_iff₀ ((P.tree hr).mass_pos k ξ)]
    exact P.tree_regular hr k ξ
  have hmass : P.cond q μ k (fun _ => P.ahead q k H ξ) ξ = P.cond q μ l G ξ * t := by
    have he := (cond_ahead_fixed (P := P) hr hh hhm k ξ (Ladder.Walk.Tame.const 1)).trans
      (cond_only hr hl ξ G (fun _ => 1))
    simpa only [mul_one] using he
  refine ⟨P.ahead q k H ξ,⟨Screen.measurable_ahead hq hhm k ξ,fun ω =>
    ⟨Screen.ahead_nonneg hr fun η => (indicator_mem hh η ω).1,
      Screen.ahead_le_one hr fun η => (indicator_mem hh η ω).2⟩,?_,?_⟩,?_⟩
  · rw [hmass]
    nlinarith
  · intro F hF hf
    have hF' : Ladder.Walk.Tame μ F := ⟨hF.1.aestronglyMeasurable,hF.2⟩
    rw [cond_ahead_fixed hr hh hhm k ξ hF',← Protocol.cond_smul]
    refine P.cond_mono hr (fun η => hF'.integrable (indicator_integrable hh hhm η))
      (fun η => (hF'.integrable (indicator_integrable hz hm' η)).const_mul _) ?_
    intro η ω
    exact (mul_le_mul_of_nonneg_right (hhz η ω) (hf ω)).trans
      (le_mul_of_one_le_left (mul_nonneg (indicator_mem hz η ω).1 (hf ω)) one_le_two)
  intro F hF
  rw [denseMean,hmass,cond_ahead_fixed hr hh hhm k ξ hF,center_eq hr hg hm l ξ hF]
  unfold H
  rw [cond_only hr hl ξ G F,Protocol.kept]
  exact mul_div_mul_right _ _ (show t ≠ 0 by linarith)

variable {Q : ↥S → SpinConfiguration N → ℝ}

omit [IsProbabilityMeasure μ] in
theorem lowSmall_congr {E E' : (SpinConfiguration N → ℝ) → ℝ}
    (hQ : ∀ a, Ladder.Walk.Tame μ (Q a))
    (h : ∀ F, Ladder.Walk.Tame μ F → E F = E' F) {p : ℤ} {R r : ℕ} {A : ℝ}
    (he : LowSmall E' Q p R r A) : LowSmall E Q p R r A := by
  have h₁ {d : ℕ} (x : Fin d → ↥S) : Tensor.joint E Q x = Tensor.joint E' Q x := by
    have h₂ : Table.Partition.moment E (fun i => Q (x i)) = Table.Partition.moment E' fun i => Q (x i) :=
      funext fun B => h _ (Ladder.Walk.Tame.prod B fun i => hQ (x i))
    rw [Tensor.joint,Tensor.joint,← Table.Partition.cumul_apply,← Table.Partition.cumul_apply,
      Table.Partition.cumul,Table.Partition.cumul,h₂]
  intro d hd t ht a
  simp only [h₁]
  exact he d hd t ht a


theorem third_reindex (E : (SpinConfiguration N → ℝ) → ℝ)
    {α : Type} [Fintype α] [DecidableEq α] (x : α → ↥S) :
    Tensor.third E Q x = Tensor.third E Q (x ∘ (Fintype.equivFin α).symm) := by
  rw [Table.Partition.third_eq,Table.Partition.third_eq,Table.Partition.removed_equiv]

omit [IsProbabilityMeasure μ] in
theorem third_eq {E E' : (SpinConfiguration N → ℝ) → ℝ}
    (hQ : ∀ a, Ladder.Walk.Tame μ (Q a))
    (h : ∀ F, Ladder.Walk.Tame μ F → E F = E' F) {α : Type} [Fintype α] [DecidableEq α]
    (x : α → ↥S) : Tensor.third E Q x = Tensor.third E' Q x := by
  rw [third_reindex E x,third_reindex E' x]
  exact third_congr hQ h _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
