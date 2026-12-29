module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Trail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.History.Mass

/-! Either unit at the entrance gives a genuine push of the
corresponding field law. Their difference at the terminal mesh
is bounded uniformly in the observation time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}


open Thermal.Exclusion.Wall.Prediction (Pin)
open Reference
variable [MeasurableSingletonClass A] {b : Spacing → Spacing}

theorem entrance (u : Rule hν hS h hψ freq δ τ g m z t)
    {H r₀ : ℝ} (hH : 0 < H) (hp : Pin H) (hr : 0 ≤ r₀)
    (hδ : Real.sqrt H*r₀ ≤ δ/2) (hτ : τ ≤ δ/2) {a k : ℕ}
    (hi : let U := Tagged.tight h freq hψ
      square (sensor U hS (boxUnit hν) (radius m L a))
        (sensor U hS b (radius m L a)) ≤ r₀^2)
    (hs : ∀ i, a ≤ i → i < a+k → accepted ν g m z t L i)
    (N : ℕ) (v : Word (A × Tag.Bits) N) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let Y := fun B => initial ν S B (Tagged.reader h ψ freq) m L a
    |entries (K.push^[k] (Y (boxUnit hν))) (box N) v -
      entries (K.push^[k] (Y b)) (box N) v| ≤
        (box N).card * Real.sqrt H * (r₀*(1/2)^k) := by
  intro K Y
  let P := fun i => a ≤ i ∧ accepted ν g m z t L i
  have hP (i) (hi : P i) := hi.2
  have hseg (i : ℕ) (hi : a ≤ i) (hi' : i < a+k) : P i := ⟨hi,hs i hi hi'⟩
  have hstart (B : Spacing → Spacing) :
      trail hS h hψ P freq g m z t B L a =
        sensor (Tagged.tight h freq hψ) hS B (radius m L a) := by
    cases a with
    | zero => rfl
    | succ a => simp only [trail,report,P,Nat.not_succ_le_self,false_and,↓reduceIte]
  have hmass (B : Spacing → Spacing) :
      (trail hS h hψ P freq g m z t B L (a+k)).mass ν v =
        entries (K.push^[k] (Y B)) (box N) v := by
    have he : run P K (initial ν S B (Tagged.reader h ψ freq) m L) a = Y B := by
      cases a with
      | zero => rfl
      | succ a => simp only [run,P,Y,Nat.not_succ_le_self,false_and,↓reduceIte]
    unfold trail
    rw [report_segment_mass _ _ _ _ _ hseg,he]
  have hc := contract u hH hp hr hδ hτ hP (b := b) (a := a) (k := k) (by
    change square (trail hS h hψ P freq g m z t (boxUnit hν) L a)
      (trail hS h hψ P freq g m z t b L a) ≤ r₀^2
    rw [hstart,hstart]
    exact hi) hseg
  rw [← hmass,← hmass]
  exact mass_distance hν hH hp (masked_repeated hν hS h hψ P freq g m z t L (a+k))
    (shape hν hS h hψ P freq g m z t b L (a+k)).2 (by positivity) hc v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
