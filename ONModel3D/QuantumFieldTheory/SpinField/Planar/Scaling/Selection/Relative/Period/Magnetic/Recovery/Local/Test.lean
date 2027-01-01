module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Read


/-! Exterior and unrestricted tests as jets of bounded
measurable functions on local graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Network Network.Flow Module
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {u q v s : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a : Spacing}


open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Magnetic.Germ (specialize formal)
open MvPowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (η : Wide) (o : F.Tables)
    {y : (ι → ℝ) → Table.Map F.Tone}

def direct (x : Table.Map F.Tone) : Table.Map (Flow.Slot.Local F u) :=
  (Cylinder.reader hA hu η).read F.ratio.property F.cost_pos F.period_pos (F.put o η.width x)

theorem direct_analytic (x : Table.Map F.Tone) : AnalyticAt ℝ (direct hA hu η o) x :=
  ((Cylinder.reader hA hu η).read_analytic _ _ _ _).comp (Flow.Slot.put_analytic o η x)

def openTest (y : (ι → ℝ) → Table.Map F.Tone) :
    Values n (Table.Map (Flow.Slot.Local F u)) :=
  expand hn ψ (direct hA hu η o ∘ y)

def exteriorTest (y : (ι → ℝ) → Table.Map F.Tone) (O : Family) :
    Values n (Table.Map (Flow.Slot.Local F u)) :=
  expand hn ψ (Flow.Slot.readAt hA hu η O o ∘ y)

theorem read_open (hy : AnalyticAt ℝ y 0) (v : Values n (Mass F u)) :
    read v (openTest hn ψ hA hu η o y) =
      pair (expand hn ψ (Cylinder.read hA hu η o ∘ y)) v :=
  congrArg (fun w => pair w v)
    (expand_map hn ψ ((direct_analytic hA hu η o _).comp hy)
      (N.eval (Flow.Slot.Local F u)).flip).symm

theorem read_exterior (hy : AnalyticAt ℝ y 0) (O : Family) (v : Values n (Mass F u)) :
    read v (exteriorTest hn ψ hA hu η o y O) =
      pair (expand hn ψ (Flow.Slot.pairing hA hu η O o ∘ y)) v :=
  congrArg (fun w => pair w v)
    (expand_map hn ψ ((Flow.Slot.readAt_analytic hA hu η O o _).comp hy)
      (N.eval (Flow.Slot.Local F u)).flip).symm

variable (L : Layout F q u k) (hq : q < 1/2) (x : Fin k → (ι → ℝ) → Mass F q)

theorem read_product (hy : AnalyticAt ℝ y 0) (hx : ∀ i, AnalyticAt ℝ (x i) 0) :
    read (multiply n (L.product η hA hq) (fun i => expand hn ψ (x i)))
      (openTest hn ψ hA hu η o y) =
      specialize ψ (formal (fun z =>
        Cylinder.read hA hu η o (y z) (L.product η hA hq (fun i => x i z)))) := by
  rw [read_open hn ψ hA hu η o hy,multiply_expand hn ψ _ x hx]
  exact pair_expand hn ψ ((Cylinder.analytic hA hu η o _).comp hy)
    ((L.product η hA hq).analyticAt.comp (AnalyticAt.pi hx))

theorem read_product_exterior (hy : AnalyticAt ℝ y 0) (hx : ∀ i, AnalyticAt ℝ (x i) 0)
    (O : Family) :
    read (multiply n (L.product η hA hq) (fun i => expand hn ψ (x i)))
      (exteriorTest hn ψ hA hu η o y O) =
      specialize ψ (formal (fun z =>
        Flow.Slot.pairing hA hu η O o (y z) (L.product η hA hq (fun i => x i z)))) := by
  rw [read_exterior hn ψ hA hu η o hy,multiply_expand hn ψ _ x hx]
  exact pair_expand hn ψ ((Flow.Slot.pairing_analytic hA hu η O o _).comp hy)
    ((L.product η hA hq).analyticAt.comp (AnalyticAt.pi hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
