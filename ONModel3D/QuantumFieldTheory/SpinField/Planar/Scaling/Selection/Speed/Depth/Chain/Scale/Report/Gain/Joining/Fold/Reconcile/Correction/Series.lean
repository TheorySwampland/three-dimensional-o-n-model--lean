module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.System

/-! Compare the product with the actual unprojected jet of the timed arm. No projection or extra division by a volume appears at the lower endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction

open Filter Finset Network PowerSeries WordJet
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open Meet.Graph (Entries)
open Reconcile.Projection (words rawGram inverse changePrice)
open scoped Classical Matrix _root_.Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {u : Wide}
    {l i k : ℕ} {K P E H δ : ℝ} {θ : X → ℤ → Table.Map F.Tone} {x : X}
    {Z : Matrix κ κ Direction}

structure Regular (B : F.Solvable ι N r o V) (u : Wide)
    (l k : ℕ) (θ : X → ℤ → Table.Map F.Tone) (x : X) (K P : ℝ) : Prop where
  analytic : ∀ i, AnalyticAt ℝ (fun z => θ z i) 0
  valid : IsUnit (rawGram F (byPeriod o u l (θ 0)))
  dual : Entries realNorm ((inverse B u l θ x).map (coeff 0)) K
  low : Entries (testNorm k 1) (Projection.scaled F (words o u l θ x) 0) P
  high : Entries (testNorm k 1) (Projection.scaled F (words o u l θ x) (l+1)) P

theorem Regular.series (hr : Regular B u l k θ x K P) (hp : F.Paid N F.bound)
    {A G : Matrix κ κ Direction} (hZ : G*Z = 1) (hz : Entries realNorm (Z.map (coeff 0)) 5)
    (ha : Entries (testNorm k 1) (A-Projection.scaled F (words o u l θ x) (l+1)) E)
    (hg : Entries (testNorm k 1) (G-Projection.scaled F (words o u l θ x) 0) E)
    (hK : 0 ≤ K) (hP : 0 ≤ P) (he : E ≤ 1) (hi : i ≤ k) (a c : κ) :
    |coeff i ((A*Z) a c) - jetValue (timed B u l a c ∘ θ) i x| ≤
      changePrice κ k (K+5) (P+1) * E := by
  obtain ⟨_,hd,ht⟩ := Projection.system B u hp θ l hr.analytic hr.valid x
  have hd' : inverse B u l θ x * Projection.scaled F (words o u l θ x) 0 = 1 := by
    rw [Projection.scaled,pow_zero,one_smul,hd]
  have hh := product hd' hZ hr.dual hz hr.high hr.low ha hg hK hP he a c
  have hc := (Projection.test_coefficient hi).trans hh
  rw [Matrix.sub_apply,map_sub,Projection.scaled,Matrix.smul_mul,Matrix.smul_apply,
    ← ht,Projection.coeff_jet] at hc
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction
end
