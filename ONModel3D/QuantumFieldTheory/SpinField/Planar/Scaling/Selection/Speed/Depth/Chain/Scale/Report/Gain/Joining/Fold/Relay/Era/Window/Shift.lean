module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Window.Length

/-! Return all measured delays to the actual depth with a common error at every retained degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Window

open Filter Asymptotics Finset Network Meet Selection.Path
open Real (exp log)
open scoped Topology

variable {l : Filter ℕ} {w J : ℕ → ℝ} {b D M d k : ℕ} {ρ σ : ℝ}


open Selection.Path.Series
open Fold.Lag (selected selected_iff depthRow actualRow)

variable {ι X : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

theorem fixed (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (hK : RefinedField l w J K)
    (b q M : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, ∀ i ≤ depth w b s,
      ‖K i (depth w D s) s q - rawColumn w J K i s q‖ ≤ w s ^ M := by
  have hv : PositiveScale (selected l w b) (w ∘ Prod.fst) :=
    ⟨Lag.selected_first.eventually hw.pos,hw.zero.comp Lag.selected_first⟩
  filter_upwards [Lag.compare_row hw hJ hn hK b q (M+1) 0 0 0 (Nat.zero_le _)] with D h
  exact selected_iff.mp (absorb hv h)

def Close (w J : ℕ → ℝ) (K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ)))
    (b a k M D s : ℕ) : Prop :=
  ∀ i ≤ 2*depth w b s, ∀ q ≤ k,
    ‖K (i*a) (depth w D s) s q - rawColumn w J K (i*a) s q‖ ≤ w s ^ M

theorem rows (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (hK : RefinedField l w J K)
    (b a k M : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, Close w J K b a k M D s := by
  have hu := (eventually_all_finset (range (k+1))).mpr
    (fun q _ => fixed hw hJ hn hK (2*(b+1)*a) q M)
  filter_upwards [hu] with D hD
  filter_upwards [delayed hw b a,(eventually_all_finset _).mpr hD] with s hs ht i hi q hq
  exact ht q (mem_range.mpr (Nat.lt_succ_of_le hq)) _ (hs i hi)

theorem Close.apply {a s : ℕ} (h : Close w J K b a k M D s)
    (x y : X) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    {i : ℕ} (hi : i ≤ 2*depth w b s) {q : ℕ} (hq : q ≤ k) (c : ι) :
    |K (i*a) (depth w D s) s q (fun _ => x) y c -
      rawColumn w J K (i*a) s q (fun _ => x) y c| ≤ w s^M := by
  let T := K (i*a) (depth w D s) s q - rawColumn w J K (i*a) s q
  have ht : ‖T‖ ≤ w s^M := h i hi q hq
  have he := T.le_of_opNorm_le ht (fun _ => x)
  simp only [prod_const,card_univ,Fintype.card_fin] at he
  have hu := (T (fun _ => x)).le_of_opNorm_le he y
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm (T (fun _ => x) y) c).trans (hu.trans ?_)
  exact (mul_le_of_le_one_right ((norm_nonneg _).trans he) hy).trans
    (mul_le_of_le_one_right ((norm_nonneg _).trans ht) (pow_le_one₀ (norm_nonneg x) hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Window
end
