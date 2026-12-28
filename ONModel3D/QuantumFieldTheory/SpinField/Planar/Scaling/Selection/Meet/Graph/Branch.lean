module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Invert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Estimates for either type of slot on a cut graph. All inverse
template costs are absorbed before increasing the requested degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open Real

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {F : ι → Slot} {L H c : ℝ} {D : ℕ}

/-- A single varying slot, with constants common to the entire graph.
The degree in the first estimate may depend on the depth multiple. -/
structure Transfer (l : Filter ι) (a : ι → ℝ) (F : ι → Slot) (H c : ℝ) (D : ℕ) : Prop where
  control : Control l a F
  stationary : ∀ᶠ s in l, |(F s).prediction| ≤ (F s).cost ∧
    |(F s).actual - (F s).prediction| ≤ exp (H * window a s - c * depth a D s)

theorem Transfer.mono (h : Transfer l a F H c D) (ha : PositiveScale l a)
    {H' c' : ℝ} (hH : H ≤ H') (hc : c' ≤ c) : Transfer l a F H' c' D := by
  refine ⟨h.control, ?_⟩
  filter_upwards [h.stationary, ha.large] with s hs hu
  exact ⟨hs.1, hs.2.trans (Real.exp_le_exp.mpr (sub_le_sub
    (mul_le_mul_of_nonneg_right hH (zero_le_one.trans hu))
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))))⟩

/-- Finite template types can be treated separately without allowing a
different order threshold at each position of a growing graph. -/
theorem Transfer.combine {β : Type*} [Finite β] (tag : ι → β)
    (h : ∀ b, Transfer (l ⊓ principal {s | tag s = b}) a F H c D) :
    Transfer l a F H c D := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro m
    have hs := eventually_all.mpr fun b =>
      eventually_inf_principal.mp ((h b).control.bounded m)
    exact hs.mono fun s he => he (tag s) rfl
  · intro R
    filter_upwards [eventually_all.mpr fun b => (h b).control.accuracy R] with m hm
    have hs := eventually_all.mpr fun b => eventually_inf_principal.mp (hm b)
    exact hs.mono fun s he => he (tag s) rfl
  · have hs := eventually_all.mpr fun b =>
      eventually_inf_principal.mp (h b).stationary
    exact hs.mono fun s he => he (tag s) rfl

theorem magnetic_transfer {t : ι → Table} {z : ι → ℝ} {B K : ℝ}
    (ha : PositiveScale l a) (h : Marker.Word l a D t z L B K c) :
    Transfer l a (fun s => magnetic (t s) (z s) (2*B)) (L * log (2*B*(1+K))) c D :=
  ⟨(word_slot ha h).1, (word_slot ha h).2⟩

theorem Template.transfer {I : Type} [Fintype I] [DecidableEq I]
    {T : ι → Template I} {K : ℝ} (ha : PositiveScale l a) (hk : 0 < K)
    (hr : ∀ᶠ s in l, (T s).Regular K)
    (hg : ∀ i j, Growth l a (fun s => (T s).entry K i j))
    (he : ∀ i j, Transfer l a (fun s => (T s).entry K i j) H c D)
    (i j : ι → I) : Transfer l a (fun s => (T s).slot K (i s) (j s)) (H+1) c D := by
  refine ⟨Template.control ha hk hr hg (fun p q => (he p q).control) i j, ?_⟩
  let J := (Fintype.card I : ℝ)^2 * K^2
  have hall := eventually_all.mpr fun p => eventually_all.mpr fun q =>
    (he p q).stationary
  filter_upwards [hr, hall, ha.window_top.eventually_ge_atTop J] with s hs hu hl
  have hb : Entries realNorm ((T s).actual - (T s).prediction)
      (exp (H * window a s - c * depth a D s)) :=
    fun p q => (hu p q).2
  refine ⟨(hs.finite (i s) (j s)).trans (show K ≤ 2*K by linarith only [hk]),
    (hs.recovery hb (i s) (j s)).trans ?_⟩
  have hv : J ≤ exp (window a s) :=
    hl.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  exact congrArg Real.exp (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
