module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale.Layer
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.View.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Result

/-! The joint entropy test at a single observation time on the two
planes of `centerstep/stream.md` and `centerstep/drift.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale

open MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side Vertex Pos)

variable {N : ℕ+} {V E : Type}
  (G : Graph N V E)

abbrev Background (N : ℕ+) (V E : Type) := (V → Spin N) × (Center E → ℝ)

def fill (q : Background N V E) (U T : Side E → ℝ) : Profile N V E := (q,joinRight U T)

def amp (q : Background N V E) (b : Bool) (i : Side E) : ℝ :=
  ‖G.A q.1 (Leaf.corner G.u G.v i) b‖ * q.2 (i.1,b)

theorem fill_positive {q : Background N V E} (hq : ∀ j, 0 < q.2 j)
    {U T : Side E → ℝ} (hu : Pos U) (ht : Pos T) : Positive (fill q U T) := by
  refine ⟨hq,?_⟩
  rintro ⟨i,_ | _⟩
  · exact hu i
  · exact ht i

theorem amp_nonneg {q : Background N V E} (hq : ∀ j, 0 < q.2 j)
    (b : Bool) : 0 ≤ amp G q b := fun _ => mul_nonneg (norm_nonneg _) (hq _).le

variable [Fintype V] [Fintype E]

def outside (N : ℕ+) (V E : Type) [Fintype V] [Fintype E] : Measure (Background N V E) :=
  (LeeYang.prior V N).prod (Measure.pi fun _ : Center E => Normal.radial)

def law (N : ℕ+) (V E : Type) [Fintype V] [Fintype E] :=
  (Stream.radial N V E).prod (XY.product (Table V E))

theorem ae_radii (I : Type) [Fintype I] :
    ∀ᵐ r ∂Measure.pi (fun _ : I => Normal.radial), ∀ i, 0 < r i :=
  ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval _ i).ae Normal.radial_pos

theorem ae_outside (N : ℕ+) (V E : Type) [Fintype V] [Fintype E] :
    ∀ᵐ q ∂outside N V E, ∀ j, 0 < q.2 j :=
  Measure.quasiMeasurePreserving_snd.ae (ae_radii _)

variable [DecidableEq V] [DecidableEq E]

def test (G : Graph N V E) (s y : ℝ) (b : Bool) (l : Profile N V E → Side E → ℝ)
    (p : Profile N V E) (θ : Table V E → Circle) :=
  Shift.probe G.u G.v (G.α p true) s y b (l p) (fun i => p.2 (i,true)) (fun a => θ (true,a))

theorem test_fill (s y : ℝ) (b : Bool) (l : Profile N V E → Side E → ℝ)
    (q : Background N V E) (U T : Side E → ℝ) (ψ θ : Vertex V E → Circle) :
    test G s y b l (fill q U T) (joinLeft ψ θ) =
      Shift.probe G.u G.v (amp G q true) s y b (l (fill q U T)) T θ := rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale
end
