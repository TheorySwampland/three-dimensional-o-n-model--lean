module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Block

/-! Select a late lag and stage of the same armed schedule, preserving the common widths, shift, rate, admissible channel and collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology
open Precision.Seed.Bare.Rooted
open Precision.Seed.Bare.Rooted.Stable
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Gain.Ladder (tri width_tri)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 6144
open Letter.Period.Magnetic.Report (vacuum)
open Speed.Depth.Chain.Lookup.Symmetry

variable {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w r M : ℕ} {L U C₀ : ℝ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
variable {A : Type} [Fintype A] {T₁ : Reader (A × Tag.Bits)}
    {σ ε : ℝ} {hε : 0 < ε} {ρ : Group3 →* Equiv.Perm A}
    {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {P₀ : Calibration.Stationary.Support ψ f g D} {aux : ℕ → Prop}
    (B : Display hν S p₀ sp y M w L U C₀)

theorem Display.pick {v : ℝ} {μ θ : Wide} {hμθ : μ.val < θ.val} {hθ : θ.val ≤ 1/10}
    (hs : ScheduleAt B.t B.J w σ P₀ ρ T₁ hε aux v hμθ hθ)
    (hv : v ∈ Set.Ioo P₀.outer B.u) (hμ : 0 < μ.val) (hh : μ.val = θ.val/2)
    (hl : Placement.loss B.X.F θ.val ≤ σ)
    {k : ℕ} (hk : 0 < k) (N : ℕ) (H₀ : ℝ) {b₀ : ℝ} (hb : 1 < b₀) :
    ∃ (R : Register B T₁ σ P₀.inner P₀.outer) (m : ℕ) (Z : Block R m),
      R.μ = μ ∧ R.θ = θ ∧ R.k = k ∧ R.b₀ = b₀ ∧
      N ≤ R.ℓ ∧ H₀ ≤ R.H ∧ N ≤ Z.a ∧ N ≤ Z.n ∧ aux m ∧
      Z.armed ρ hε (Chain.Lookup.interior ψ f g m ((width m:ℝ)^Δ) D) := by
  obtain ⟨G,hg,Y,hY,hvac,hr,hc,z,δ,hδ,hδ',hu,hℓ⟩ := hs M k B.height hk
  obtain ⟨ℓ,⟨L₀,hH⟩,hN⟩ := (hℓ.and (eventually_ge_atTop N)).exists
  obtain ⟨H,h,hH'⟩ := (hH.and (eventually_ge_atTop H₀)).exists
  let R : Register B T₁ σ P₀.inner P₀.outer :=
    ⟨v,hv,μ,θ,hμ,hh,hμθ,hθ,hl,k,hk,G,hg,Y,hY,hvac,hr,hc,z,δ,hδ,hδ',hu,ℓ,L₀,H,b₀,hb⟩
  obtain ⟨T,hT,j,i,C,hC,c,ha⟩ := h b₀ hb
  obtain ⟨a,⟨z₀,P,D',hn⟩,ha'⟩ := (ha.and (eventually_ge_atTop N)).exists
  obtain ⟨n,⟨g₀,hd,hr,hb',hi,hx,hq,hg'⟩,hn'⟩ := (hn.and (eventually_ge_atTop N)).exists
  let m := level R.supply (tri w) (a+n)
  let Z : Block R m := ⟨T,hT,j,i,C,hC,a,z₀,P,D',n,rfl,g₀,hd,hr,hb',hi,hx,c (a+n)⟩
  exact ⟨R,m,Z,rfl,rfl,rfl,rfl,hN,hH',ha',hn',hq,hg'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
