module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.State

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Linked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Shrink


/-! Read the sampled magnetic sheet on the local jet basis. The
table is evaluated on a single atom before extending to all masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link

open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open Network Network.Flow Module Finset
open Flow.Slot (Room Mass price point)
open Flow.Mark (Book Space gram panel)
open Flow.Mark.Book (Remote)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries
open QFTInfra.Foundation (Point)
open scoped Topology Classical

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide}
    {n M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}

local notation "J" => Jet ℂ n
local notation "Q" => Flow.Slot.Local F q
local notation "E" => Values n (Mass F q)


set_option synthInstance.maxHeartbeats 160000 in
def trace (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n) : Mark.Trace ι J where
  take f := Separated.along hn ψ (Germ.sample Z M f)
  fixed c := by
    change Germ.specialize ψ (Germ.formal (fun _ => c)) = _
    rw [← mul_one (Germ.specialize ψ _),Recovery.constant,Mark.Trace.scalar_one]
  congr h := congrArg _ (Flow.Slot.Grid.congr Z M h)
  mul hf hg := by rw [Germ.sample_mul Z M hf hg,map_mul]
  sum hf := by rw [Germ.sample_sum Z M hf,map_sum]

def priceAt (F : Network.Flow.Frame κ) (q : ℝ) (η : Wide) (w : Flow.Slot.Local F q) := price F η.val w.val

omit [Fintype κ] in
theorem point_read (h : Room F q η γ) (hy : AnalyticAt ℝ y 0)
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (O : Family) (w : Q) (b : J) :
    Local.read (Power.pure b (point η w))
      (exteriorTest hn ψ h.fit.one h.upper η o y O) =
      (trace hn ψ).diagram o η y (join O w.val) * b := by
  rw [read_exterior hn ψ h.fit.one h.upper η o hy,Recovery.pair_pure,
    evaluate_expand hn ψ ((Flow.Slot.pairing_analytic h.fit.one h.upper η O o _).comp hy)]
  refine congrArg (· * b) (congrArg (Separated.along hn ψ)
    (congrArg (Germ.sample Z M) (funext fun z => ?_)))
  exact Flow.Slot.pairing_point _ _ _ _ _ _ _

structure Sheet (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (h : Room F q η γ) (o : F.Tables) (y : (ι → ℝ) → Table.Map F.Tone) where
  book : Book κ
  eq : F.ends = book.ends
  form : Space J →ₗ[J] J
  dual : Module.End J (κ → J)
  inverse : ∀ z, gram F form (dual z) = z
  similar : Mark.Similar form
  keeps : ∀ g : Signed (Fin 2), Mark.Keeps form g
  stable : Mark.Orbit.Invariant book J
  factor : J
  dilates : Mark.Dilates (Mark.moment form) F.ratio factor
  rate : ℝ
  strong : 1 ≤ rate
  printed : book.Printed form dual F
    (fun w => (rate⁻¹)^count w.2 • (trace hn ψ).diagram o η y w)
  analytic : AnalyticAt ℝ y 0
  placement : Flow.Slot.Placement F q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
