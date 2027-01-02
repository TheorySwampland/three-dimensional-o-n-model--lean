module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Parallel
import Mathlib.Tactic.Ring

/-! An exact identity on every logarithmic window determines a congruence on the full discounted sequence. Use a slower discount for the discarded tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Lag.Ordinary
open scoped Topology

variable {X A B C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ}
    {P : Family ℕ X (Flow.Seq A)} {Q : Family ℕ X (Flow.Seq B)}
    {D : ℕ → Family ℕ X A} {H : ℕ → Family ℕ X B}
    {D' D'' : ℕ → Family ℕ X A} {H' : ℕ → Family ℕ X B}

private def difference (D D' : ℕ → Family ℕ X A) (n s : ℕ) (x : X) (i : ℕ) :=
  D i s n (fun _ => x) - D' i s n (fun _ => x)

private theorem plain_difference {P' : Family ℕ X (Flow.Seq A)}
    (h : Encodes k D P) (h' : Encodes k D' P') (n s : ℕ) (x : X) (i : ℕ) :
    unscale k i (P s n (fun _ => x) - P' s n (fun _ => x)) =
      difference D D' n s x i := by
  rw [map_sub,difference]
  exact congrArg₂ (· - ·)
    (congrArg (fun p => p s n (fun _ => x)) (h.plain i))
    (congrArg (fun p => p s n (fun _ => x)) (h'.plain i))

theorem Parallel.local (hw : PositiveScale l w) (h : Stacked l D) (h' : Stacked l D')
    (he : ∀ n b : ℕ, ∀ᶠ s in l, ∀ i ≤ depth w b s, ∀ x,
      D i s n (fun _ => x) = D' i s n (fun _ => x)) :
    Parallel l w v D D' := by
  intro k hk
  obtain ⟨P,hP,hp⟩ := h k hk
  obtain ⟨Q,hQ,hq⟩ := h' k hk
  obtain ⟨T,hT,ht⟩ := h _ (longBlock_ne hk)
  obtain ⟨U,hU,hu⟩ := h' _ (longBlock_ne hk)
  refine ⟨P,Q,hP,hQ,hp,hq,Close.modulo ?_ v⟩
  intro n N
  obtain ⟨b,hb⟩ := (extend_lags (X := X) (E := A) hw hk n N).exists
  have hh : OnWindow l w k n N b (difference D D' n) := by
    refine ⟨0,le_rfl,?_⟩
    filter_upwards [he n b] with s hs x i hi
    rw [difference,hs i hi,sub_self,norm_zero,zero_mul,zero_mul]
  obtain ⟨C,hC,h₀⟩ := hb (bounded_sub ht hu) (plain_difference hT hU n) hh
  have hl : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  refine uniform_lag k (mul_nonneg hC two_pos.le) ?_
  filter_upwards [hl.eventually h₀] with z hz i
  rw [plain_difference hP hQ]
  exact (price_entry hk (mul_nonneg hC (norm_nonneg _)) (hz z.2 i)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
