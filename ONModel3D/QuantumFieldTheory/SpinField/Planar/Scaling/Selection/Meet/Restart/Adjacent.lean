module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Converge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Update

/-! Compare adjacent restart depths at the same final physical
scale. One chain starts a step later, on the corresponding coarser
mesh. Only the chosen conditional rows enter the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open Reference MeasureTheory Filter Critical NonGaussian
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {μ : FieldLaw 2} {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d freq z t : ℝ} {g : J → RealTest} {F : Filter ℕ}
    (h : Tag.Fits ν ε f R e d)

def row (ψ : RealTest) (freq : ℝ) (g : J → RealTest) (m : ℕ)
    (z t : ℝ) (L n : ℕ) :=
  (Tree.iterate (Tag.update ψ f R e freq g m z t) (Tag.ideal ν ψ f R h.continuous e freq L) n).output

def Adjacent (F : Filter ℕ) (ψ : RealTest) (freq : ℝ) (g : J → RealTest)
    (m : ℕ) (z t : ℝ) : Prop :=
  ∃ δ : ℕ → ℝ, Summable δ ∧ ∀ n i, ∀ η : ℝ, 0 < η → ∀ᶠ L in F,
    (∫ σ, distance (row h ψ freq g m z t L (n+1))
      (row h ψ freq g m z t (Tree.combine m L) n) i σ ∂ν.toMeasure) ≤ δ n + η

variable [MeasurableSingletonClass A]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hψ : Stair.Interior ψ)

include hψ hS in
theorem samples {L : ℕ → ℕ}
    (hl : Tendsto (fun i => law ν S (boxUnit hν) (mesh (L i))) F (𝓝 μ)) :
    Samples F ν (fun i => Tag.ideal ν ψ f R h.continuous e freq (L i))
      ((reader h ψ freq).sensor.draw μ) := by
  have he := (regular h ψ freq).samples (tight h freq hψ) hS hl
  simp_rw [original hν hS h hψ] at he
  exact he

include hψ hS in
theorem limit [F.NeBot]
    (hv : Tendsto (fun L => law ν S (boxUnit hν) (mesh L)) F (𝓝 μ))
    (hv' : Tendsto (fun L => law ν S (boxUnit hν) (mesh (Tree.combine m L))) F (𝓝 μ))
    (ha : Adjacent h F ψ freq g m z t) :
    let K := update ψ f R e freq g m z t
    ∃ T : Table (A × Tag.Bits), ∀ V x,
      Tendsto (fun n => entries (K.push^[n] ((reader h ψ freq).sensor.draw μ)) V x)
        atTop (𝓝 (T V x)) := by
  intro K
  obtain ⟨δ,hs,hd⟩ := ha
  refine Samples.converge (K := K) interior
    (samples h hν hS hψ (L := id) hv) (samples h hν hS hψ (L := Tree.combine m) hv') hs ?_
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
