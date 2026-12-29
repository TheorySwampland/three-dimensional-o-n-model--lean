module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! A cofinal subsequence preserves the eventual rational bounds of
every member of a countable family of real readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Filter Set

theorem cofinal {U : Filter ℕ} [U.NeBot] {D : Type*} [Countable D]
    (hU : U ≤ atTop) (f : ℕ → D → ℝ) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ p : D,
      (∀ x y : ℝ, x < y → (∀ᶠ i in U, y ≤ f i p) → ∀ᶠ n in atTop, x < f (j n) p) ∧
      (∀ x y : ℝ, x < y → (∀ᶠ i in U, f i p ≤ x) → ∀ᶠ n in atTop, f (j n) p < y) := by
  let L := {a : D × ℚ // ∀ᶠ i in U, (a.2 : ℝ) ≤ f i a.1}
  let H := {a : D × ℚ // ∀ᶠ i in U, f i a.1 ≤ (a.2 : ℝ)}
  let lower (a : L) : Set ℕ := {i | (a.1.2 : ℝ) ≤ f i a.1.1}
  let upper (a : H) : Set ℕ := {i | f i a.1.1 ≤ (a.1.2 : ℝ)}
  let F : Filter ℕ := (⨅ a : L, 𝓟 (lower a)) ⊓ ⨅ a : H, 𝓟 (upper a)
  have hUF : U ≤ F :=
    le_inf (le_iInf fun a => le_principal_iff.mpr a.2)
      (le_iInf fun a => le_principal_iff.mpr a.2)
  have : F.IsCountablyGenerated := by
    dsimp [F,L,H]
    infer_instance
  have hn : NeBot (F ⊓ map (id : ℕ → ℕ) atTop) :=
    (show U.NeBot from inferInstance).mono (le_inf hUF (by simpa only [map_id] using hU))
  obtain ⟨j,hj,hF⟩ := subseq_tendsto_of_neBot hn
  have hl : ∀ a : L, Tendsto j atTop (𝓟 (lower a)) :=
    tendsto_iInf.mp (hF.mono_right (show F ≤ ⨅ a : L, 𝓟 (lower a) from inf_le_left))
  have hh : ∀ a : H, Tendsto j atTop (𝓟 (upper a)) :=
    tendsto_iInf.mp (hF.mono_right (show F ≤ ⨅ a : H, 𝓟 (upper a) from inf_le_right))
  refine ⟨j,hj,fun p => ⟨?_,?_⟩⟩
  · intro x y hxy h
    obtain ⟨q,hx,hy⟩ := exists_rat_btwn hxy
    have hq : ∀ᶠ i in U, (q : ℝ) ≤ f i p := h.mono fun _ hi => hy.le.trans hi
    exact (tendsto_principal.mp (hl ⟨(p,q),hq⟩)).mono fun _ hi => hx.trans_le hi
  intro x y hxy h
  obtain ⟨q,hx,hy⟩ := exists_rat_btwn hxy
  have hq : ∀ᶠ i in U, f i p ≤ (q : ℝ) := h.mono fun _ hi => hi.trans hx.le
  exact (tendsto_principal.mp (hh ⟨(p,q),hq⟩)).mono fun _ hi => hi.trans_lt hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
