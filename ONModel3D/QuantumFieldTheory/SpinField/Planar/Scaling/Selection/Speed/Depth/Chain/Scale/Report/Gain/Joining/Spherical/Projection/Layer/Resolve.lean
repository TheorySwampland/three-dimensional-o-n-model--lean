module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Ready

/-! For the concrete derivatives at the chosen widths, construct a
single projected system with the correct singleton input, unchanged
spatial actions and uniform stability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Tower

variable {n b m : ℕ} {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K M D C c κ μ a τ γ σ : ℝ}

open QFTInfra.Foundation (Point)

variable {q : W →L[ℝ] E} {s j : E →L[ℝ] W} {T : Point 2 → W →L[ℝ] W}
    {e : ℝ}


variable (r : ∀ n, Sheet W k n) (A : ∀ n, (r (n*b)).V →L[ℝ] (r n).V)
    (t : Path b m c a τ) (z : Z → Space)

structure Consecutive (μ D γ : ℝ) (T : Point 2 → W →L[ℝ] W) : Prop where
  one : ∀ i : Fin m,
    let n := t.n i.succ
    (r (n*b)).c.Step (r n).c (r (n*b)).u (r n).u (A n) μ T
  many : ∀ i : Fin m,
    let n := t.n i.succ
    ∀ s ∈ (r (n*b)).c.live, (∀ x : Cell (n*b), s ≠ {x}) → ∀ v : (r (n*b)).G s,
      Canvas.Column (A n) (around n b 2) (D*(b:ℝ)^(-γ)) s v

abbrev Projected (K : ℝ) (E Z : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  System (fun i => (r (t.n i)).V) (fun i => Cell (t.n i)) E Z (4*K^2)

structure Verifies (g : Projected r t K E Z) (σ e : ℝ) (q : W →L[ℝ] E) (s j : E →L[ℝ] W) :
    Prop where
  control : g.Control (((b:ℝ)^(-σ))^2)
  transfer : ∀ i, g.A i = Guide.step r A (t.next i)
  read : ∀ i x, g.Q i x = bundle (fun _ => q) ((r (t.n i)).c.get _ (r (t.n i)).u x)
  insert : ∀ i x, g.S i x = (r (t.n i)).c.put _ (r (t.n i)).u (fun y => s (x y))
  initial : ∀ x, g.J x = (r (t.n 0)).c.put _ (r (t.n 0)).u (fun y => j (x y))
  error : ‖g.J‖ * (‖1-(g.Q 0).comp g.J‖ * 2) ≤ e
  weights : ∀ l i, g.r l i = rate (t.n i) τ a (z l)
  support : ∀ l i, (r (t.n i)).family.Weights (g.P l i) (g.r l i)

theorem resolve [CompleteSpace E] (p : Choice b c κ)
    (h : Ready b γ c C K e q s j T) (hb : Budget b γ c κ C k K μ D σ τ a)
    (hd : Consecutive r A t μ D γ T) :
    ∃ g : Projected r t K E Z, Verifies r A t z g σ e q s j := by
  obtain ⟨⟨f,rfl,rfl,rfl⟩,hr,hw,hj,hc,he⟩ := h
  let a₀ : Run f k K μ D z p t :=
    ⟨hb.guide f z p,r,A,fun i => ⟨hd.one i,hd.many i⟩,j,hr,hw,hj,hc⟩
  refine ⟨a₀.system,a₀.control hb.positive hb.gap hb.room,fun _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,a₀.microscopic,?_,fun _ _ => rfl,?_⟩
  · exact ((a₀.ladder.site 0).error f.q j (hb.unitCost.trans hb.unitBound) hj).trans he
  exact fun l i => (r _).weights hb.unitCost hb.unitBound τ a z l

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
