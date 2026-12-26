module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Support
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Flip

/-! Independently place the two planes and the central Gaussian phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection

open Finset MeasureTheory PhaseDiagram
open Four.Stream (Graph Frame History Profile Center Branch frames radial)
open LeeYang (prior)
open scoped ENNReal

open QuantumFieldTheory.SpinField.Critical.Charge
  (spinProj_preserving discLaw joined joined_preserving)

abbrev Spins (V : Type) := (V → Circle) × (V → Circle)
abbrev Phases (V E : Type) := Spins V × (Center E → Circle)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]

theorem place_preserving (V : Type) [Fintype V] {a b : Fin N} (hab : a ≠ b) :
    MeasurePreserving (Function.uncurry (Large.Plane.place hab))
      ((prior V N).prod (XY.product V)) (prior V N) := by
  have h := measurePreserving_pi (fun _ : V => sphereLaw N) (fun _ => discLaw a b)
    (fun _ => spinProj_preserving hab)
  have hp := (joined_preserving V hab).comp (h.prod (MeasurePreserving.id (XY.product V)))
  have e : Function.uncurry (Large.Plane.place (I := V) hab) =
      joined V hab ∘ Prod.map (fun (σ : V → Spin N) i =>
        QuantumFieldTheory.SpinField.Critical.Charge.spinProj a b (σ i)) id := by
    funext p i
    rfl
  rw [e]
  exact hp

def place (G : Graph N V E) (p : (V → Spin N) × Spins V) :=
  G.pose p.1 (fun l => if l then p.2.1 else p.2.2)

omit [Fintype E] in
theorem pose_preserving (G : Graph N V E) :
    MeasurePreserving (place G)
      ((prior V N).prod ((XY.product V).prod (XY.product V))) (prior V N) := by
  have h := measurePreserving_prodAssoc (prior V N) (XY.product V) (XY.product V)
  have hp := (place_preserving V G.axes.cd).comp
    (((place_preserving V G.axes.ab).prod (MeasurePreserving.id (XY.product V))).comp (h.symm _))
  have e : place G = Function.uncurry (Large.Plane.place G.axes.cd) ∘
      (Prod.map (Function.uncurry (Large.Plane.place G.axes.ab)) id ∘
        MeasurableEquiv.prodAssoc.symm) := by
    funext p i
    rfl
  rw [e]
  exact hp

theorem sitewise (I : Type) [Fintype I] {X Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] {f : X × Y → Z}
    (hf : MeasurePreserving f (μ.prod ν) ρ) :
    MeasurePreserving (fun q : (I → X) × (I → Y) => fun i => f (q.1 i, q.2 i))
      ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : I => ν))
      (Measure.pi fun _ : I => ρ) := by
  have h := measurePreserving_arrowProdEquivProdArrow X Y I (fun _ => μ) (fun _ => ν)
  exact (measurePreserving_pi _ _ (fun _ : I => hf)).comp (h.symm _)

theorem parallel {X Y Z A B C : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} {π : Measure A} {κ : Measure B} {η : Measure C}
    [SFinite μ] [SFinite ν] [SFinite π] [SFinite κ] {f : X × Y → Z} {g : A × B → C}
    (hf : MeasurePreserving f (μ.prod ν) ρ) (hg : MeasurePreserving g (π.prod κ) η) :
    MeasurePreserving (fun p : (X × A) × (Y × B) =>
      (f (p.1.1,p.2.1),g (p.1.2,p.2.2))) ((μ.prod π).prod (ν.prod κ)) (ρ.prod η) :=
  (hf.prod hg).comp Decay.Product.Square.shuffle_preserving

def base (G : Graph N V E) (p : ((V → Spin N) × (Center E → ℝ)) × Phases V E) :
    Stream.Base N V E := (place G (p.1.1,p.2.1),fun i => (p.1.2 i : ℂ) * p.2.2 i)

abbrev phases (V E : Type) [Fintype V] [Fintype E] : Measure (Phases V E) :=
  ((XY.product V).prod (XY.product V)).prod (XY.product (Center E))

theorem base_preserving (G : Graph N V E) :
    MeasurePreserving (base G)
      (((prior V N).prod (Measure.pi fun _ : Center E => Normal.radial)).prod (phases V E))
      (Stream.reference N V E) :=
  parallel (pose_preserving G) (sitewise (Center E) Normal.polar_preserving)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection
end
