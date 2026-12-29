module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Near

/-! A nearby entrance evolves by the exact product rule. Every
intermediate row satisfies the same hypotheses for contracting its
signed derivative in the local reference cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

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
local notation "Ω" => SpinConfiguration 2

def stages {B : Type} [Fintype B] {L : ℕ} (P : Sensor B 0 L) (m : ℕ)
    (K : Site → Word B m → Law B) : ∀ i, Sensor B 0 (radius m L i)
  | 0 => P
  | i+1 => (one (stages P m K i) m K).output

theorem stages_continuous {B : Type} [Fintype B] (P : Sensor B 0 L) (m : ℕ)
    (K : Site → Word B m → Law B)
    (hp : ∀ i a, Continuous fun σ => (P.read σ i).mass a) (n : ℕ) :
    ∀ i a, Continuous fun σ => ((stages P m K n).read σ i).mass a := by
  induction n with
  | zero => exact hp
  | succ _ ih => exact one_continuous _ m K ih

variable {P : Sensor (A × Tag.Bits) 0 L} {k : ℕ} {H r₀ η : ℝ}

theorem Joint.admissible (u : Joint hν hS h hψ freq δ τ g m z t η)
    (hH : 0 < H) (hp : Pin H) (hr₀ : 0 ≤ r₀) (hδ : Real.sqrt H * r₀ ≤ δ/2)
    (hτ : τ ≤ δ/2) (ha : Tag.Aligned L P.read) (hr : Repeated L P.read)
    (hi : square (Tag.ideal ν ψ f R h.continuous e freq L) P ≤ r₀^2)
    (hs : ∀ i < k, accepted ν g m z t L i) :
    let K := Mask.update ψ f R e freq g m z t
    Admissible ν ψ e freq δ (stages P m K k) := by
  intro K
  let B := accepted ν g m z t L
  let Q := masked hν hS h hψ B freq g m z t L
  have hfull : ∀ i ≤ k, let W := stages P m K i
      Tag.Aligned (radius m L i) W.read ∧ Repeated (radius m L i) W.read ∧
      square (Q i) W ≤ r₀^2 := by
    intro i hi'
    induction i with
    | zero =>
      refine ⟨ha,hr,?_⟩
      simpa only [Q,masked,report,Tagged.original hν hS h hψ freq,stages,radius] using hi
    | succ i ih =>
      obtain ⟨hA,hR,hQ⟩ := ih (by omega)
      have hh := (u.rule.calibrated L B (fun _ h' => h') i).2.mono
        ((min_le_right _ _).trans ((min_le_left _ _).trans hτ))
      have hW := Seed.admissible hν hH hp hr₀ hδ hh hA hR hQ
      have hstep : B i := hs i hi'
      have hc := u.rule.contracts hstep (u.rule.admissible (P := B) (fun _ h' => h') i) hW
      refine ⟨Mask.updated ψ f R e freq g m z t (P := stages P m K i) hA 0,
        hR.iterate (K := K) (fun _ => rfl) 0,?_⟩
      simp only [Q,masked,report,hstep,↓reduceIte,Tagged.Omit.rule,stages]
      exact hc.trans ((div_le_self (square_nonneg _ _) (by norm_num)).trans hQ)
  obtain ⟨hA,hR,hQ⟩ := hfull k le_rfl
  have hh := (u.rule.calibrated L B (fun _ h' => h') k).2.mono
    ((min_le_right _ _).trans ((min_le_left _ _).trans hτ))
  exact Seed.admissible hν hH hp hr₀ hδ hh hA hR hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
