module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Outside
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Transfer

/-! The exponential test at intermediate steps of the six-panel exchange,
os/vector/surface.md, lines 54–64. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {p : Side → Panel} {s : Finset Side} {i : Side}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)} {F : SpinConfiguration N → ℝ}

def centersOf (p : Side → Panel) (s : Finset Side) : Finset Site :=
  s.biUnion fun i => (p i).center

def patch (D : Finset Site) (σ τ : SpinConfiguration N) : SpinConfiguration N :=
  fun x => if x ∈ D then σ x else τ x

def losses (p : Side → Panel) (hβ : 0 ≤ β) (s : Finset Side) (σ τ : SpinConfiguration N) : ℝ :=
  ∑ i ∈ s, (p i).loss hβ σ τ

def stage (p : Side → Panel) (F : SpinConfiguration N → ℝ) (hβ : 0 ≤ β)
    (s : Finset Side) (σ τ : SpinConfiguration N) : ℝ :=
  Real.exp (F (patch (centersOf p s) σ τ) - losses p hβ s σ τ)

def insertRow (P : Panel) (ω : SpinConfiguration N) (x : Pattern N P.base) : SpinConfiguration N :=
  fillRegion P.center ω (movePattern N (Pi.single P.k (P.t+1+P.r)) P.base x)

theorem continuous_patch (D : Finset Site) :
    Continuous (Function.uncurry (patch (N := N) D)) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ D
  · simpa only [Function.uncurry_def,patch,ite_eq_left hx] using
      (show Continuous fun z : SpinConfiguration N × SpinConfiguration N => z.1 x from
        (continuous_apply x).comp continuous_fst)
  · simpa only [Function.uncurry_def,patch,ite_eq_right hx] using
      (show Continuous fun z : SpinConfiguration N × SpinConfiguration N => z.2 x from
        (continuous_apply x).comp continuous_snd)

theorem continuous_losses (p : Side → Panel) (hβ : 0 ≤ β) (s : Finset Side) :
    Continuous (Function.uncurry (losses (N := N) p hβ s)) :=
  continuous_finsetSum _ fun i _ => (p i).continuous_loss hβ

theorem continuous_stage (p : Side → Panel) (hF : Continuous F) (hβ : 0 ≤ β) (s : Finset Side) :
    Continuous (Function.uncurry (stage p F hβ s)) :=
  ((hF.comp (continuous_patch _)).sub (continuous_losses p hβ s)).rexp

theorem continuous_insertRow (P : Panel) (ω : SpinConfiguration N) :
    Continuous (insertRow P ω) := by
  refine (continuous_fillRegion P.center).comp (continuous_const.prodMk ?_)
  let a : Site := Pi.single P.k (P.t+1+P.r)
  change Continuous (movePattern N a P.base)
  refine continuous_pi fun x => ?_
  obtain ⟨i,rfl⟩ := (moveIndex a P.base).surjective x
  simp only [movePattern_apply]
  exact continuous_apply i

theorem insertRow_eq (P : Panel) (ω ξ : SpinConfiguration N) :
    insertRow P ω (P.row ξ) = patch P.center ξ ω := P.fill_row ω ξ

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
