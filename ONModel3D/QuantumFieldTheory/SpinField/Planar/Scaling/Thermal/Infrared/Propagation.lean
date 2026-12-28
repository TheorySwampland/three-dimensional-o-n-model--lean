module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Contraction

/-! Pass the comparison at a fixed magnification to the two successive
upper limits. The outer radius selects the worst sequence and the
worst fine mesh. The same mesh need not maximize the inner wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical.Interaction Filter
open scoped Topology

variable {L : ℕ → Row} {P : FieldLaw 2} {G d : ℝ → ℝ} {H : Dipole} {α D : ℝ}
  {E : FieldLaw 2 → ℝ}

private theorem WallBound.subseq_level {m : ℝ → ℝ → ℝ} (h : WallBound m D)
    {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) (j : ℕ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : level m (S ∘ φ) j ≤ level m S j := by
  have hl : ∀ᶠ i in map φ atTop, 0 ≤ m (S i) (2^j * S i) :=
    hφ.eventually ((h.row hS j).mono fun _ hi => hi.1)
  exact hφ.limsup_comp_le_limsup (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le
    (isBoundedUnder_of_eventually_le ((h.row hS j).mono fun _ hi => hi.2))

private theorem front_bound {S : ℕ → ℝ} {j : ℕ} {a : ℝ}
    (h : ∀ b : ℝ, a < b → ∀ᶠ i in atTop, front L G H S j i < b)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    limsup (front L G H S j ∘ φ) atTop ≤ a := by
  have hn : ∀ᶠ i in atTop, 0 ≤ (front L G H S j ∘ φ) i :=
    Eventually.of_forall fun _ => Row.cost_nonneg ..
  have hb := (hφ.eventually (h _ (lt_add_one a))).mono fun _ hi => hi.le
  exact (limsup_le_iff (isBoundedUnder_of_eventually_ge hn).isCoboundedUnder_le
    (isBoundedUnder_of_eventually_le hb)).mpr fun b h' => hφ.eventually (h b h')

/-- Raw diagonal estimates imply the fixed-ratio recurrence used in
the dyadic start of the singlet line. -/
theorem ComparisonAtScale.transfer (h : ComparisonAtScale L P G E H) (hi : Initial L G H D)
    (hgap : ∀ Q ∈ cluster P G, ∀ Δ : ℝ, Scales Q Δ → E Q + 4*α ≤ 4*Δ)
    (he : ∀ (s : ℕ → ℝ) (Y : FieldLaw 2) (Δ e : ℝ),
      Limit P G d s Y Δ e → Scales Y Δ ∧ e = E Y) :
    Transfer P G d (wallCost L G H) α := by
  obtain ⟨C, hC, B, hB, n, hc⟩ := h
  have hCB : C ≤ C * B := le_mul_of_one_le_right hC.le hB
  refine ⟨C*B, hC.trans_le hCB, n, fun S Q Δ e hl => ?_⟩
  obtain ⟨hs, rfl⟩ := he S Q Δ e hl
  have hQ : Q ∈ cluster P G := ⟨S, hl.large, hl.field.1⟩
  refine ⟨hgap Q hQ Δ hs, fun j b hb => ?_⟩
  obtain ⟨V, hV, hV', T, ht⟩ := hc Q hQ Δ hs
  obtain ⟨ψ, hψ, hw⟩ := hi.wall_bound.realize hl.large (j+b)
  have hl' := hl.subseq hψ
  obtain ⟨good, hg, ha⟩ := ht (S ∘ ψ) hl'.large hl'.field j b hb
  obtain ⟨v, hv, hvt, houter, hinner⟩ := hi.fixed hl'.large j (j+b) hg
  obtain ⟨φ, hφ, hcmp, F, hF, hf⟩ := ha v hv hvt
  have hw' : Tendsto (front (L ∘ v) G H (S ∘ ψ) (j+b)) atTop
      (𝓝 (level (wallCost L G H) S (j+b))) := by
    simpa only [sub_add_cancel, zero_add, Function.comp_def] using houter.add hw
  rw [(hw'.comp hφ.tendsto_atTop).limsup_eq] at hcmp
  refine hcmp.trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.read hF hf) hC.le
  · have hu := (front_bound hinner hφ.tendsto_atTop).trans
      (hi.wall_bound.subseq_level hl.large j hψ)
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (by positivity))
      (hi.wall_bound.level_bounds hl.large j).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
