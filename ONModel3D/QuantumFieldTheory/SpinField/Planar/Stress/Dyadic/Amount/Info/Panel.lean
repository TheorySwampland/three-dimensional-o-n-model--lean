module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Footprint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Information

/-!
# The actual report table of a candidate block

A finite index type may include additional readings. Unused rows are
set to zero, keeping all Gaussian coordinates in the same space. The
local family requires every incident report of the chosen color and
allows a prescribed subset of the other color.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

open QFTInfra.Foundation Height.Distance

variable {I : Type} [Fintype I] (N : Nets) (W : Grid.Window) (ν : Grid.Law)
    (r : ℕ) (ω : Nets.Sample) (b : Bool) (j : I → Nets.Label) (A : Finset I)

open scoped Classical in
def kept (x : Profile) (u : I × Fin 2) : Observable :=
  if u.1 ∈ A then
    W.channel ν r N.k (N.length (j u.1).1) ω.1 (N.varying ω b x (j u.1))
      (N.point ω (j u.1)) none u.2
  else 0

omit [Fintype I] in
theorem measurable_kept (u : I × Fin 2) :
    Measurable fun p : Profile × SpinConfiguration 2 => kept N W ν r ω b j A p.1 u p.2 := by
  classical
  by_cases hu : u.1 ∈ A
  · simp only [kept,ite_eq_left hu]
    exact W.measurable_channel ν r N.k (N.length (j u.1).1)
      (g := fun _ => ω.1) (z := fun _ => N.point ω (j u.1)) measurable_const
      (N.varying_measurable ω b (j u.1)) measurable_const none u.2
  · simp only [kept,ite_eq_right hu]
    exact measurable_const

private theorem fixed_profile (f : Profile → Observable)
    (hf : Measurable (fun p : Profile × SpinConfiguration 2 => f p.1 p.2)) (x : Profile) :
    Measurable (f x) :=
  hf.comp (show Measurable (fun σ : SpinConfiguration 2 => (x,σ)) from measurable_prodMk_left)

omit [Fintype I] in
theorem kept_measurable (x : Profile) (u : I × Fin 2) :
    Measurable (kept N W ν r ω b j A x u) :=
  fixed_profile (fun y => kept N W ν r ω b j A y u)
    (measurable_kept N W ν r ω b j A u) x

def touches (c : Site) (L : ℕ) (v : Site) (i : Nets.Label) : Prop :=
  ∃ x ∈ N.footprint r ω i, x ∈ ball c L v 3

structure Panel (c : Site) (L : ℕ) (v : Site) : Prop where
  comparable : N.Comparable
  fits : ∀ a, N.length a ≤ width L
  inside : ball c L v 4 ⊆ box r
  distinct : Set.InjOn j (A : Set I)
  incident : ∀ u ∈ A, touches N r ω c L v (j u)
  full : ∀ i : Nets.Label, i.1 = b → touches N r ω c L v i → ∃ u ∈ A, j u = i

def smallAt (c : Site) (L : ℕ) (v : Site) (w : Point 2) (J : Finset Site) : ℝ :=
  ∫ η, meanGap c L (kept N W ν r ω b j A (Height.level N.k N.D (w,η)))
    (kept_measurable N W ν r ω b j A _) v J ∂Height.uniform

/-- Uniform local smallness at a fixed block multiplier and fixed design. -/
def LocalEstimate (ν : Grid.Law) (k : ℕ) (W : Grid.Window) (D m ξ : ℝ) : Prop :=
  ∀ᶠ ℓ : ℝ in atTop, ∀ {I : Type} [Fintype I] (N : Nets), N.k = k → N.D = D →
    ∀ (r : ℕ) (ω : Nets.Sample) (b : Bool), N.length b = ℓ →
    let L := ⌊m * ℓ⌋₊
    ∀ (j : I → Nets.Label) (A : Finset I) (c v : Site), Panel N r ω b j A c L v →
      ∀ w ∈ cell, ∀ J ∈ pinsets v, smallAt N W ν r ω b j A c L v w J ≤ ξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
