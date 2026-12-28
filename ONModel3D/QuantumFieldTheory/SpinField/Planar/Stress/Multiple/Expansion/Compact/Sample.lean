module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Select

/-! A single diagonal selection controls all separated points in the
fixed dense sequence. Equality of the limiting analytic functions then
follows from continuity, without assuming continuity of a pointwise
target in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter
open scoped Topology ContDiff

open Fixed Fixed.Construction
open TopologicalSpace
open Fixed.Gap.Compact (pointLimit atPoint OnDense)

variable {m : ℕ} {H G G' : Config 2 m → ℝ} {x : Config 2 m}
    {a : ℕ → Spacing} {F : ℕ → (Fin m → Site) → ℝ}

structure Witness (H G : Config 2 m → ℝ) : Prop where
  analytic : ∀ y, Function.Injective y → AnalyticAt ℝ G y
  agree : ∀ i : ℕ, Function.Injective (denseSeq (Config 2 m) i) →
    G (denseSeq (Config 2 m) i) = H (denseSeq (Config 2 m) i)

theorem Witness.unique (h : Witness H G) (h' : Witness H G') (hx : Function.Injective x) :
    G x = G' x := by
  by_contra hn
  have hp := (h.analytic x hx).continuousAt.prodMk_nhds (h'.analytic x hx).continuousAt
  have he : ∀ᶠ y in 𝓝 x, G y ≠ G' y := hp.eventually
    ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hn)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨i,hi,hin⟩ := (denseRange_denseSeq (Config 2 m)).exists_mem_open
    (Metric.isOpen_ball.inter (isOpen_injective_config m)) ⟨x, Metric.mem_ball_self hr, hx⟩
  exact (hs hi) ((h.agree i hin).trans (h'.agree i hin).symm)

theorem Witness.derivatives (h : Witness H G)
    (hh : ∀ y, Function.Injective y → ∃ L, Witness H L ∧ H y = L y)
    (hx : Function.Injective x) (I : List (Fin m × Fin 3)) :
    Fixed.derivatives I G x = Fixed.derivatives I H x := by
  refine derivatives_congr ?_ I
  filter_upwards [(isOpen_injective_config m).mem_nhds hx] with y hy
  obtain ⟨L,hL,he⟩ := hh y hy
  exact (h.unique hL hy).trans he.symm

open scoped Classical

/-- Arbitrarily set the unused, non-injective probes to zero. -/
def checkAt (H : Config 2 m → ℝ) (i : ℕ) : ℝ :=
  if Function.Injective (denseSeq (Config 2 m) i) then H (denseSeq (Config 2 m) i) else 0

def grid (b : Spacing) (f : (Fin m → Site) → ℝ) (I : List (Fin m × Fin 3))
    (x : Config 2 m) : ℝ := differences b I f (Stencil.site b ∘ x)

theorem grid_zero (b : Spacing) (f : (Fin m → Site) → ℝ) (x : Config 2 m) :
    grid b f [] x = f (Stencil.site b ∘ x) := rfl

theorem Matched.grid (h : Matched a F H x) (ha : Vanishing a) (I : List (Fin m × Fin 3)) :
    Tendsto (fun j => Compact.grid (a j) (F j) I x) atTop (𝓝 (derivatives I H x)) :=
  h.limit I _ (Fixed.Gap.Compact.representatives ha x)

theorem checked (ha : Vanishing a) (hc : Fixed.Construction.Difference.HasCharts a F)
    (hq : ∀ i, Tendsto (fun j => checkAt (grid (a j) (F j) []) i) atTop
      (𝓝 (checkAt H i))) (I : List (Fin m × Fin 3))
    {x : Config 2 m} {u : ℕ → Config 2 m}
    (hx : Function.Injective x) (hu : Tendsto u atTop (𝓝 x)) :
    Witness H (pointLimit a F) ∧
      Tendsto (fun j => grid (a j) (F j) I (u j)) atTop
        (𝓝 (derivatives I (pointLimit a F) x)) := by
  have he (i) (hi : Function.Injective (denseSeq (Config 2 m) i)) :
      Tendsto (atPoint a F (denseSeq (Config 2 m) i)) atTop
        (𝓝 (H (denseSeq (Config 2 m) i))) := by
    simpa only [checkAt, ite_eq_left hi, grid_zero] using! hq i
  have hd : OnDense a F := fun i hi => (he i hi).cauchySeq
  refine ⟨⟨fun _ hy => hd.analytic hc ha hy, fun i hi => (he i hi).limUnder_eq⟩, ?_⟩
  have hm := hd.differences hc ha tendsto_id I _ x hx (Stencil.tendsto_config ha hu)
  rw [one_mul] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end
