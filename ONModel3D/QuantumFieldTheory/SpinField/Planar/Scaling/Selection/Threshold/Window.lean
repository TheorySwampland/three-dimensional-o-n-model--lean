module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Multiplicity
import Mathlib.Tactic.Choose

/-! A whole narrow invariant magnetic band has rank bounded by the
central multiplicity. This controls splitting into nearby energies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold

open Filter Set TopologicalSpace
open scoped Topology InnerProductSpace

namespace Fiber

variable (P : Fiber) (δ : ℝ)

/-- All invariant magnetic levels in the closed window about three. -/
def window : Submodule ℝ P.E :=
  ⨆ d : Icc (3 - δ) (3 + δ), (P.magnetic ⊓ P.invariant) ⊓ level P.heat d

instance window_finite : FiniteDimensional ℝ (P.window δ) := by
  apply Submodule.finiteDimensional_of_le (S₂ := band P.heat (3 + δ))
  exact iSup_le fun d => inf_le_right.trans (level_le_band d.property.2)

theorem window_le : P.window δ ≤ P.magnetic ⊓ P.invariant :=
  iSup_le fun _ => inf_le_left

theorem cubic_le_window {δ : ℝ} (hδ : 0 ≤ δ) : P.cubic ≤ P.window δ :=
  le_iSup (fun d : Icc (3 - δ) (3 + δ) =>
    (P.magnetic ⊓ P.invariant) ⊓ level P.heat d)
    ⟨3, sub_le_self _ hδ, le_add_of_nonneg_right hδ⟩

private theorem window_heat (x : P.E) (hx : x ∈ P.window δ) :
    P.heat.toLinearMap x ∈ P.window δ := by
  suffices h : P.window δ ≤ (P.window δ).comap P.heat.toLinearMap from h hx
  refine iSup_le fun d y hy => ?_
  change P.heat y ∈ P.window δ
  have he : P.heat y = Real.exp (-d.val) • y := Module.End.mem_eigenspace_iff.mp hy.2
  rw [he]
  apply (P.window δ).smul_mem
  exact (le_iSup (fun d : Icc (3 - δ) (3 + δ) =>
    (P.magnetic ⊓ P.invariant) ⊓ level P.heat d) d) hy

private theorem energy_in_window {v : P.E} (hv : v ∈ P.window δ) (hne : v ≠ 0)
    {a : ℝ} (he : v ∈ Module.End.eigenspace P.heat.toLinearMap a) :
    ∃ d : Icc (3 - δ) (3 + δ), v ∈ level P.heat d := by
  by_contra h
  have horth : P.window δ ≤ (Module.End.eigenspace P.heat.toLinearMap a)ᗮ := by
    refine iSup_le fun d y hy => ?_
    have hne' : Real.exp (-d.val) ≠ a := by
      intro e
      apply h
      exact ⟨d, by rwa [level, e]⟩
    exact P.symmetric.orthogonalFamily_eigenspaces.pairwise hne' hy.2
  exact hne (inner_self_eq_zero.mp ((horth hv) _ he))

/-- Diagonalize the heat step on the window to obtain a table with one
energy per row, without a constant-multiplicity assumption. -/
theorem window_frame {k : ℕ} (hk : k ≤ Module.finrank ℝ (P.window δ)) :
    ∃ (x : Fin k → P.E) (d : Fin k → ℝ), Orthonormal ℝ x ∧
      (∀ i, x i ∈ P.magnetic) ∧ (∀ i, x i ∈ P.invariant) ∧
      (∀ i, x i ∈ level P.heat (d i)) ∧ (∀ i, d i ∈ Icc (3 - δ) (3 + δ)) := by
  have hs := P.symmetric.restrict_invariant (P.window_heat δ)
  let B := hs.eigenvectorBasis rfl
  let y (i : Fin k) := B (Fin.castLE hk i)
  let x (i : Fin k) : P.E := (y i).val
  have ho : Orthonormal ℝ x :=
    (B.orthonormal.comp (Fin.castLE hk) (Fin.castLE_injective hk)).comp_linearIsometry
      (P.window δ).subtypeₗᵢ
  have hlevel (i : Fin k) : ∃ d : Icc (3 - δ) (3 + δ), x i ∈ level P.heat d := by
    refine P.energy_in_window δ (y i).property (ho.ne_zero i)
      (a := hs.eigenvalues rfl (Fin.castLE hk i)) (Module.End.mem_eigenspace_iff.mpr ?_)
    exact congrArg Subtype.val (hs.apply_eigenvectorBasis rfl (Fin.castLE hk i))
  choose d hd using hlevel
  exact ⟨x, fun i => (d i).val, ho, fun i => (P.window_le δ (y i).property).1,
    fun i => (P.window_le δ (y i).property).2, hd, fun i => (d i).property⟩

end Fiber

namespace Stable

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {F : X → Fiber}

/-- Jointly vary the law and shrink the window to the central level.
A larger rank would give too many independent vectors at the limit. -/
theorem window_bound (h : Stable F) {p : X} (hne : 3 ∉ (F p).bottoms) :
    ∀ᶠ z : X × ℝ in 𝓝 (p, 0),
      Module.finrank ℝ ((F z.1).window z.2) ≤ (F p).multiplicity := by
  by_contra hn
  obtain ⟨z, hz, hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  obtain ⟨hp, hδ⟩ := (Prod.tendsto_iff _ _).mp hz
  have hu := (tendsto_const_nhds (x := (3 : ℝ))).add hδ
  have hl := (tendsto_const_nhds (x := (3 : ℝ))).sub hδ
  rw [add_zero] at hu
  rw [sub_zero] at hl
  obtain ⟨L, hL⟩ := hu.bddAbove_range
  obtain ⟨σ, hσ, M, hM, ⟨c⟩⟩ := h p _ hp (max 3 L)
  choose x d ho hm hi he hd using fun n =>
    (F (z n).1).window_frame (z n).2 (Nat.succ_le_of_lt (lt_of_not_ge (hbad n)))
  refine (Nat.not_succ_le_self _) (c.frame_limit ((le_max_left _ _).trans hM) hne
    (fun n => x (σ n)) (fun n => d (σ n)) (fun n => ho (σ n)) (fun n => hm (σ n))
    (fun n => hi (σ n)) (fun n => he (σ n)) ?_ ?_)
  · exact fun n i => (hd (σ n) i).2.trans
      ((hL (mem_range_self (σ n))).trans ((le_max_right _ _).trans hM))
  · intro i
    exact (tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => (hd n i).1)
      (fun n => (hd n i).2)).comp hσ.tendsto_atTop

/-- One positive width works on a whole neighborhood. On a piece of
constant central multiplicity the whole window is the central space. -/
theorem exists_window (h : Stable F) {p : X} (hne : 3 ∉ (F p).bottoms) :
    ∃ δ > (0 : ℝ), ∀ᶠ q in 𝓝 p,
      Module.finrank ℝ ((F q).window δ) ≤ (F p).multiplicity ∧
      ((F q).multiplicity = (F p).multiplicity → (F q).window δ = (F q).cubic) := by
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp (h.window_bound hne)
  obtain ⟨δ, hδV, hδ⟩ :=
    ((show ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ V from mem_nhdsWithin_of_mem_nhds hV).and
      self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hU] with q hq
  have hle : Module.finrank ℝ ((F q).window δ) ≤ (F p).multiplicity :=
    hsub (mk_mem_prod hq hδV)
  refine ⟨hle, fun hm => ?_⟩
  exact (Submodule.eq_of_le_of_finrank_le ((F q).cubic_le_window (le_of_lt hδ))
    (hle.trans_eq hm.symm)).symm

end Stable
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold
