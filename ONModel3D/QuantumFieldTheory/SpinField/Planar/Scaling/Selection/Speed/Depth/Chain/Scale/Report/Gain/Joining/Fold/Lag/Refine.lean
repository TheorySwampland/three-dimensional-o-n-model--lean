module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.MeasuredLag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Refinement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

/-! The physical comparison is needed only for lags in a
finite multiple of the logarithmic window. The block length used
to prove boundedness is allowed to exceed the physical one. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Real (exp log)

variable {ι X : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ} {d : ℕ → X} {v : Family ℕ X X}
    {V : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {S : Family ℕ X (Flow.Seq (Flow.Column X (ι → ℝ)))}
    {D : Family ℕ X (Table.Map (ℕ × (ι × ι)))}

def Mild (l : Filter ℕ) (V : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) : Prop :=
  ∀ ε > (0:ℝ), ∀ n, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i, ‖V i s n‖ ≤ C * exp (ε * i)

structure FiniteLags (l : Filter ℕ) (w : ℕ → ℝ) (k : ℕ) (d : ℕ → X) (v : Family ℕ X X)
    (D : Family ℕ X (Table.Map (ℕ × (ι × ι))))
    (V : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) : Prop where
  cut : ∀ s, ∃ L, ∀ i ≥ L, V i s = 0
  bound : Mild l V
  successor : Mild l (fun i s => V i (s+1))
  rebase : ∀ n N b : ℕ, ∀ᶠ m in atTop, OnWindow l w k n N b (centeredError V d m n)
  slide : ∀ n N b : ℕ, OnWindow l w k n N b (shiftError V v n)
  arms : ∀ n N : ℕ, ∀ᶠ b in atTop,
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) (a : ι),
      |V 0 s n (fun _ => x) y a - lag_sum k D V (depth w b) s n x y a| ≤
        C * ‖w s ^ N * ‖x‖ ^ n‖ * ‖y‖

omit [DiscreteMeasurableSpace ι] in
theorem FiniteLags.full (h : FiniteLags l w k d v D V)
    (hw : PositiveScale l w) (hk : k ≠ 0) (hd : Tendsto d l (𝓝 0)) (hv : BoundedCoeff l v) :
    LagEstimates l w k d v D V := by
  obtain ⟨S,he⟩ := pack_cut (longBlock k) h.cut
  have ht := longBlock_ne hk
  have hs := he.priced ht (h.bound _ (lag_rate_pos ht))
  have hn := he.next.priced ht (h.successor _ (lag_rate_pos ht))
  exact ⟨h.cut,h.bound _ (lag_rate_pos hk),h.successor _ (lag_rate_pos hk),
    he.centered hw hk hd hs hn h.rebase,he.shifted hw hk hv hs hn h.slide,h.arms⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Start the insertion at a depth linear in its lag. Sum the
refinement errors first, then use an arbitrarily small growth
exponent only at that initial depth. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Real (exp log)

variable {ι X : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ} {d : ℕ → X} {v : Family ℕ X X}
    {V : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {S : Family ℕ X (Flow.Seq (Flow.Column X (ι → ℝ)))}
    {D : Family ℕ X (Table.Map (ℕ × (ι × ι)))}

open Meet.Weight (start allowanceCost)

variable {E : Type*} [NormedAddCommGroup E]

theorem initial_price {c C K A ε δ : ℝ} (hc : 0 < c)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hd : 0 < δ)
    (i : ℕ) {u v : E}
    (he : exp (ε * Meet.Weight.start C i - δ * i) ≤ exp (δ/2) * exp (-(δ/2) * i))
    (h : Refines c K (Meet.Weight.start C i) u v) (hu : ‖u‖ ≤ A * exp (ε * Meet.Weight.start C i)) :
    ‖v‖ ≤ allowanceCost K A c δ * exp (δ * i) := by
  have hh := h.bound hc hK
  have hi : exp (-(δ/2) * i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos hd).le) (Nat.cast_nonneg _))
  have he' := he.trans (mul_le_of_le_one_right (Real.exp_pos _).le hi)
  rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _)] at he'
  have hf := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hl := add_nonneg (div_nonneg hK (sub_nonneg.mpr hf.le)) hK
  have hv : ‖v‖ ≤ ‖u‖ + ‖u-v‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le u (u-v)
  rw [allowanceCost,add_mul]
  refine hv.trans (add_le_add (hu.trans ?_) (hh.trans ?_))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he' hA
  apply mul_le_mul_of_nonneg_left _ hl
  refine Real.exp_le_exp.mpr (le_trans ?_ (mul_nonneg hd.le (Nat.cast_nonneg _)))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _)

def FromRefinement (l : Filter ℕ) (V : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) : Prop :=
  ∀ n, ∃ C ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ K ≥ (0:ℝ),
  ∀ ε > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ᶠ s in l, ∀ i,
    V i s n ≠ 0 → ∃ u, Refines c K (Meet.Weight.start C i) u (V i s n) ∧
      ‖u‖ ≤ A * exp (ε * Meet.Weight.start C i)

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
theorem FromRefinement.mild (h : FromRefinement l V) : Mild l V := by
  intro δ hd n
  obtain ⟨C,hC,c,hc,K,hK,h⟩ := h n
  obtain ⟨ε,hε,he⟩ := Meet.Weight.allowance hC hd
  obtain ⟨A,hA,h₀⟩ := h ε hε
  have hp := hK.trans (Meet.Weight.allowanceCost_ge (δ := δ) hK hA hc)
  refine ⟨_,hp,?_⟩
  filter_upwards [h₀] with s hs i
  by_cases hz : V i s n = 0
  · rw [hz,norm_zero]
    exact mul_nonneg hp (Real.exp_pos _).le
  obtain ⟨u,hu,ha⟩ := hs i hz
  exact initial_price hc hK hA hd i (he _ (Nat.cast_nonneg _)) hu ha


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

end
