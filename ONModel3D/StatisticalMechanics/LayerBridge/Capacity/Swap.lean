module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Model
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Exchange a set of coordinates between independent configurations.
After fixing the separating shell this identifies the two products of
partition functions in ising-ii/center.md, lines 37–44, and
os/vector/bridge.md, lines 40–48. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open MeasureTheory LeeYang

variable {I : Type*} [DecidableEq I] {N : ℕ+}

def splice (S : Finset I) (σ τ : I → Spin N) : I → Spin N :=
  fun i => if i ∈ S then τ i else σ i

variable [Fintype I]

theorem splice_preserving (S : Finset I) :
    MeasurePreserving (fun p : (I → Spin N) × (I → Spin N) =>
      (splice S p.1 p.2, splice S p.2 p.1))
      ((prior I N).prod (prior I N)) ((prior I N).prod (prior I N)) := by
  let f (i : I) (p : Spin N × Spin N) :=
    (if i ∈ S then p.2 else p.1, if i ∈ S then p.1 else p.2)
  let m := (sphereLaw N).prod (sphereLaw N)
  have hf (i : I) : MeasurePreserving (f i) m m := by
    by_cases hi : i ∈ S
    · simp only [f, ite_eq_left hi]
      exact Measure.measurePreserving_swap
    · simp only [f, ite_eq_right hi]
      exact MeasurePreserving.id m
  have hπ := measurePreserving_pi (fun _ => m) (fun _ => m) hf
  have he := measurePreserving_arrowProdEquivProdArrow (Spin N) (Spin N) I
    (fun _ => sphereLaw N) (fun _ => sphereLaw N)
  exact he.comp (hπ.comp (he.symm _))

theorem log_swap (S : Finset I) {H G F K : (I → Spin N) → ℝ}
    (hH : Continuous H) (hG : Continuous G) (hF : Continuous F) (hK : Continuous K)
    (he : ∀ σ τ, H σ + G τ = F (splice S σ τ) + K (splice S τ σ)) :
    Real.log (partition H) + Real.log (partition G) =
      Real.log (partition F) + Real.log (partition K) := by
  rw [← Real.log_mul (LeeYang.partition_pos hH).ne' (LeeYang.partition_pos hG).ne',
    ← Real.log_mul (LeeYang.partition_pos hF).ne' (LeeYang.partition_pos hK).ne']
  apply congrArg Real.log
  let W (p : (I → Spin N) × (I → Spin N)) := Real.exp (F p.1) * Real.exp (K p.2)
  have hw : Continuous W := (hF.rexp.comp continuous_fst).mul (hK.rexp.comp continuous_snd)
  have hs := splice_preserving (N := N) S
  unfold partition
  rw [← integral_prod_mul, ← integral_prod_mul]
  refine Eq.trans ?_ ((integral_map hs.aemeasurable hw.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ p, W p ∂μ) hs.map_eq))
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [W, ← Real.exp_add, he]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
