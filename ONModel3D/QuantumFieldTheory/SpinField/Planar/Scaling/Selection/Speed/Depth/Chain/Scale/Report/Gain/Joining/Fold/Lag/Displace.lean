module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Price
import Mathlib.Tactic.Abel

/-! Use a finite common-depth rebase only after choosing the losses needed through the intermediate order. Two coarse tails free the final Taylor order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open Meet.Weight (actual start)
open Real (exp)
open scoped Topology Ring

variable {l : Filter ℕ} {w J : ℕ → ℝ}
    {ι X : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

theorem displace (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (hK : RefinedField l w J K)
    (hg : Growth l w J K) {k : ℕ} (hk : k ≠ 0) {d : ℕ → X}
    (hd : ∀ᶠ s in l, ‖d s‖ ≤ w s)
    (n N b : ℕ)
    (hm : ∀ᶠ D in atTop, ∀ᶠ m in atTop, OnWindow l w k n N b (fun s x i =>
      depthRow w K D 1 0 0 (s,i) n (fun _ => x) -
        Move.rebase (depthRow w K D 0 0 0) (d ∘ Prod.fst) m (s,i) n (fun _ => x))) :
    ∀ᶠ m in atTop, OnWindow l w k n N b (centeredError (rawColumn w J K) d m n) := by
  let j := n + N
  have hj : n ≤ j := Nat.le_add_right _ _
  have h₀ : 1 + N ≤ j-n+1 := by unfold j; omega
  have ht : Tendsto Prod.fst (selected l w b) l := selected_first
  have ha : ∀ᶠ z in selected l w b,
      ‖(d ∘ Prod.fst) z‖ ≤ (w ∘ Prod.fst) z ∧ (w ∘ Prod.fst) z ≤ 1 :=
    ht.eventually (hd.and (hw.zero.eventually_le_const zero_lt_one))
  have hy : Tendsto (d ∘ Prod.fst) (selected l w b) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (ha.mono fun _ h => h.1) (hw.zero.comp ht))
  have hb := (eventually_all_finset (range (j+1))).mpr
    (fun i _ => compare_row hw hJ hn hK b i N 0 0 0 (by decide))
  obtain ⟨D,hD,he,hp,hq⟩ := (hm.and (hb.and ((hg.coarse hw hJ b).and
    (compare_row hw hJ hn hK b n N 1 0 0 le_rfl)))).exists
  filter_upwards [hD,eventually_ge_atTop j] with m h₁ h₂
  have hleft := Move.coarse_tail hp ha hj h₀ h₂
  have hmid := Move.rebase_difference (p := depthRow w K D 0 0 0)
    (q := actualRow w J K 0 0) hy hj he
  have hright := Move.coarse_tail (actual_coarse hw hJ hK b) ha hj h₀ h₂
  have hsum := hq.neg_left.add ((hleft.add hmid).sub hright)
  refine add_cost hk ?_ hsum h₁
  intro s i x
  rw [centeredError,_root_.add_apply,_root_.neg_apply,_root_.sub_apply,_root_.sub_apply,
    _root_.add_apply,_root_.sub_apply,_root_.sub_apply,_root_.sub_apply]
  change _ - _ = -(_ - rawColumn w J K i (s+1) n (fun _ => x)) +
    ((_ - _) + (_ - _) - (Move.rebase (rawColumn w J K i) d m s n (fun _ => x) - _)) + _
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
