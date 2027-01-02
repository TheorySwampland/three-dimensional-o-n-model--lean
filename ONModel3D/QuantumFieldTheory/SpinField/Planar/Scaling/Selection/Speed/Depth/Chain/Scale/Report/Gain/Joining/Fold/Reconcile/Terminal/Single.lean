module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Absolute.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Terminal

/-! Record the actual predicted reading and its original one-letter measurement on the same terminal field, with their honest positions and support kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Terminal

open Critical Reference Network Finset TreeJet WordJet
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Contact (Words)
open Survey (Index)
open Relay.Layout (Readout level domain)
open Absolute (actual list placed Realizes)
open Lag.Puncture (original source)
open scoped Classical

variable {κ A X : Type} [Fintype κ] [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {b : Book κ} {R ρ r : Spacing}
    {t : F.Tone} {u : Words t} {m N j B n k s l P D : ℕ}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {lab : Fin 2 → A → ℝ} {x : X} {σ δ ε H A₂ C : ℝ}
    {h : Relay.Layout.Context K N j B n 0 R ρ F b ε r}
    {f : ℕ → Readout A Direction m N j ρ} {Q : Model (↥(domain m j) → A)}
    {a : Index (list b t l u) → Location.Index b n}

def region (m N j : ℕ) (ρ : Spacing) (F : Flow.Frame κ) (r : Spacing)
    (z : Location.Index b n) : Set Site :=
  ↑(Layout.outer m (j^N) (Layout.diameter ρ (actual F r z)) (actual F r z).1)

def sample (h : Relay.Layout.Context K N j B n 0 R ρ F b ε r) (z : Location.Index b n) :=
  (placed h z).sample h.interior

def point (h : Relay.Layout.Context K N j B n 0 R ρ F b ε r) (z : Location.Index b n) :=
  Expense.pointKernel A ⟨(actual F r z).1,Relay.Restore.Terminal.point_mem (placed h z)⟩

def Measured (h : Relay.Layout.Context K N j B n 0 R ρ F b ε r)
    (Q : Model (↥(domain m j) → A)) (f : ℕ → Readout A Direction m N j ρ)
    (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X)
    (k : ℕ) (H A₂ : ℝ) : Prop :=
  ∀ z : Location.Index b n, Relay.Positive.Leg Q (sample h z) (point h z) (region m N j ρ F r z)
    k 1 (exp (H*j)) (exp (-A₂*j)) (original lab U s j x (actual F r z))
    (f z.index (actual F r z))

theorem predicted (h : Relay.Layout.Context K N j B n 0 R ρ F b ε r)
    (f : ℕ → Readout A Direction m N j ρ) (z : Location.Index b n) :
    report (sample h z) (f z.index (actual F r z)) =
      Endpoint.measured h f z.index z.point z.color :=
  (Endpoint.measured_at h f z.valid z.point z.bound z.color).symm

theorem prediction (h : Relay.Layout.Context K N j B n 0 R ρ F b ε r)
    (f : ℕ → Readout A Direction m N j ρ) (ha : Realizes b r t l u a) :
    (∏ i, report (sample h (a i)) (f (a i).index (actual F r (a i)))) =
      ((u.map (Absolute.labels b t)).map
        (Location.assign F b (Signal.step F l) r n (Endpoint.measured h f))).prod := by
  rw [ha.product]
  exact prod_congr rfl fun i _ => predicted h f (a i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Terminal
end
