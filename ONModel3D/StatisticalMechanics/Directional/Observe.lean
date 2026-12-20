module

public import ONModel3D.StatisticalMechanics.Directional.Restrict
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Kernel.Defs

/-! Independent reports on all sites and the probability of each finite
record, ising-ii/random.md, lines 11, 32 and 112–114. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory ProbabilityTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β)

def observeKernel : Kernel (SpinConfiguration N) M.Record where
  toFun σ := Measure.infinitePi fun i : Site => (M.symbol (σ i)).toMeasure
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_measurableCylinders (α := fun _ : Site => M.Letter)).symm
      isPiSystem_measurableCylinders
    intro s hs
    obtain ⟨B, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hs
    simp only [Measure.infinitePi_cylinder (X := fun _ : Site => M.Letter) (s := B) _ hS]
    have he : S = ⋃ u : ↥S, ({u.val} : Set (M.Word B)) := by ext u; simp
    have hd : Pairwise (fun u v : ↥S => Disjoint ({u.val} : Set (M.Word B)) {v.val}) :=
      fun _ _ h => Set.disjoint_singleton.mpr (mt Subtype.ext h)
    rw [he]
    simp only [measure_iUnion hd (fun u => M.word_singleton B u.val), M.symbol_pi]
    exact Measurable.tsum fun u =>
      (M.likelihood_continuous B (M.extend B u.val)).measurable.ennreal_ofReal

theorem observeKernel_apply (σ : SpinConfiguration N) :
    M.observeKernel σ = Measure.infinitePi fun i : Site => (M.symbol (σ i)).toMeasure := rfl

instance observeKernel_isMarkovKernel : IsMarkovKernel M.observeKernel where
  isProbabilityMeasure σ := by rw [M.observeKernel_apply]; infer_instance

theorem observe_word (B : Finset Site) (σ : SpinConfiguration N) (u : M.Word B) :
    (M.observeKernel σ) {z | M.word B z = u} =
      ENNReal.ofReal (M.likelihood B (M.extend B u) σ) := by
  rw [M.observeKernel_apply, ← M.symbol_pi]
  exact Measure.infinitePi_cylinder (X := fun _ : Site => M.Letter) (s := B) _
    (M.word_singleton B u)

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
