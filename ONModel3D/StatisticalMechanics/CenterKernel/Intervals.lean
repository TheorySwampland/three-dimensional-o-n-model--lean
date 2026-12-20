module

public import ONModel3D.StatisticalMechanics.CenterKernel.Comparison
public import ONModel3D.StatisticalMechanics.CenterKernel.Strip

/-! Simultaneous separation on all sufficiently long subintervals,
center-kernel/rigid.md, lines 12–26 and 85–90, and latent.md, line 63. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison

variable {N : ℕ+} (c : Comparison N)

def separated (a b : ℕ) (ε d : ℝ) (σ τ : SpinConfiguration N) : Prop :=
  ∀ u v : ℕ, a ≤ u → u ≤ v → v ≤ b → (c.L : ℝ)^ε ≤ ((v-u+1 : ℕ) : ℝ) →
    d * ((v-u+1 : ℕ) : ℝ) * Real.log (2*c.L) ≤ distance (c.band u v) σ τ

theorem measurableSet_separated (a b : ℕ) (ε d : ℝ) :
    MeasurableSet {z : SpinConfiguration N × SpinConfiguration N | c.separated a b ε d z.1 z.2} := by
  apply IsClosed.measurableSet
  simp only [separated, Set.ofPred_forall]
  refine isClosed_iInter fun u => isClosed_iInter fun v => ?_
  refine isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (continuous_distance (c.band u v))

theorem band_mono {a b u v : ℕ} (hu : a ≤ u) (hv : v ≤ b) :
    c.band u v ⊆ c.band a b :=
  Finset.sdiff_subset_sdiff (c.inner_mono hv) (c.inner_mono (Nat.sub_le_sub_right hu 1))

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison
end
