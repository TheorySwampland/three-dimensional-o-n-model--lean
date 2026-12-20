module

public import ONModel3D.StatisticalMechanics.CenterKernel.Bridge
public import ONModel3D.StatisticalMechanics.CenterKernel.Plan

/-! The real port vectors for a finite family of crossing bonds. The
sum of the two vectors is the signal with C = I in center-kernel/latent.md,
lines 29–63. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {B D S U V Γ : Finset Site}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)} {T : Finset Site} {I : Finset LatticeBond}

abbrev Layer (N : ℕ+) (I : Finset LatticeBond) := PiLp 2 fun _ : ↥I => SpinSpace N

def signal (I : Finset LatticeBond) (f : LatticeBond → Site) (β : ℝ)
    (σ : SpinConfiguration N) : Layer N I :=
  WithLp.toLp 2 (fun e : ↥I => Real.sqrt β • (σ (f e.val)).val)

def total (D : Finset Site) (I : Finset LatticeBond) (β : ℝ) (σ : SpinConfiguration N) :
    Layer N I :=
  signal I (inside D) β σ + signal I (outside D) β σ

theorem continuous_signal (I : Finset LatticeBond) (f : LatticeBond → Site) (β : ℝ) :
    Continuous (signal (N := N) I f β) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun e =>
    (continuous_const (y := Real.sqrt β)).smul (continuous_spin N (f e.val)))

theorem continuous_total (D : Finset Site) (I : Finset LatticeBond) (β : ℝ) :
    Continuous (total (N := N) D I β) :=
  (continuous_signal _ _ _).add (continuous_signal _ _ _)

theorem depends_signal {f : LatticeBond → Site} (h : ∀ e ∈ I, f e ∈ S) (β : ℝ) :
    DependsOn (signal (N := N) I f β) (S : Set Site) := by
  intro σ τ he
  unfold signal
  congr 1
  exact funext fun e => congrArg (fun s : Spin N => Real.sqrt β • s.val)
    (he _ (h e.val e.property))

theorem Cut.depends_total (h : Cut D S T U V) (β : ℝ) :
    DependsOn (total (N := N) D (bridges D U) β) ((S ∪ T : Finset Site) : Set Site) := by
  intro σ τ he
  exact congrArg₂ (· + ·)
    (depends_signal h.start β (fun x hx => he x (Finset.mem_union_left _ hx)))
    (depends_signal h.finish β (fun x hx => he x (Finset.mem_union_right _ hx)))

theorem signal_inner (hβ : 0 ≤ β) (I : Finset LatticeBond) (f g : LatticeBond → Site)
    (σ τ : SpinConfiguration N) :
    ⟪signal I f β σ, signal I g β τ⟫_ℝ =
      β * ∑ e ∈ I, ⟪(σ (f e)).val, (τ (g e)).val⟫_ℝ := by
  rw [PiLp.inner_apply,← Finset.sum_coe_sort I,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [signal,WithLp.ofLp_toLp,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,Real.mul_self_sqrt hβ]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
