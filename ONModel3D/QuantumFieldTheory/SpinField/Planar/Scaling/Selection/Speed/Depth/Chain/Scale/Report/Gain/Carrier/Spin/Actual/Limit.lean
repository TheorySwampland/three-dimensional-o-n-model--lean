module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Sequence

/-! For every fixed delay, the actual hidden function tracks the
reduced radial recursion. Its coordinates converge to the corresponding
column of the fixed kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedKernel normalizedLaw Measured)
open Selection.Network.Height.Window (readings inner outer synth)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Shear.Positive (vacuum)
open ContinuousLinearMap (adjoint)
open Recursion.Hop (states states_zero states_succ wideRow coefficientMap)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ q : ℝ} {p : RealTest} {S : LatticeFamily}
    {m : ℕ} {R c : Spacing} {r : ℕ → ℕ → ℕ} {a : ℕ → ℕ} {I : Type} [Fintype I]
    [FiniteDimensional ℝ (low Q Δ q)]
    (h : WallSequence ν S p Q R m r a) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (s : Radial.System Q Δ) (hj : Joint Q) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (hm : 8 ≤ width m) (hR : R.val < 1/4096) (hc : c.val ≤ R.val) (hc₁ : c.val ≤ 1)
    (e : OrthonormalBasis I ℝ (low Q Δ q)) (F : I → readings (chamber 0 c))
    (Y : I → readings (remote 0 unit))
    (hclose : ‖(adjoint (synth e (outer s ∘ Y))).comp (synth e (inner s hc₁ ∘ F))-1‖ ≤ 1/4)

local notation "v" => vacuum (normalizedKernel Q) Δ
local notation "f₀" => wallMap s e hc F
local notation "g₀" => wideRow R (adjoint (synth e (outer s ∘ Y)))

include h hp hw hQ hR hc₁ hclose

theorem WallSequence.state (j : I) (l : ℕ) :
    Tracks hν S s R (fun n => r n (a n+1+l))
      (fun n => cellState hν hS R e F Y m (r n) (a n) (Pi.single j 1) l)
      (states s hj ho hm v f₀ g₀ l (e j)) := by
  induction l with
  | zero =>
    simp only [cellState_zero,states_zero,Nat.add_zero]
    exact h.step hS hp hw hQ hj ho hm
      (tracks_lowAt_basis hν hS s e F hj ho h.large hR (h.axial hν hS hp hQ) hc j)
      (fun n => lowAt_even hν hS e F ((h.steps n).positive _) _)
  | succ l ih =>
    let t := h.right.tail l
    have hs (n) := cellState_supported (hν := hν) (hS := hS) (R := R) e F Y
      (a n) (Pi.single j 1) hm (h.steps n) l
    have hlim := Tracks.coefAt_limit e ih hS hj t.large hR (t.axial hν hS hp hQ)
      (fun n => (hs n).2) hc F Y hc₁ hclose
    have hc' := tracks_lowAt hν hS s e F hj ho t.large hR (t.axial hν hS hp hQ) hc hlim
    simp only [cellState_succ,states_succ]
    exact t.step hS hp hw hQ hj ho hm (ih.sub hc') fun n => Even.sub (hs n).1
      (lowAt_even hν hS e F ((h.steps n).positive _) _)

/-- The coefficient at any fixed lag after the entry of a single column. -/
theorem WallSequence.kernel (j : I) (l : ℕ) :
    Tendsto (fun n => kernelAt m (r n) (lowAt hν hS R e F ∘ r n) (coefAt hν hS R e F Y ∘ r n)
      (a n) (Pi.single j 1) l) atTop
      (𝓝 fun k => ⟪e k,coefficientMap f₀ g₀ (states s hj ho hm v f₀ g₀ l (e j))⟫) := by
  have ht := h.state hν hS hp hw hQ s hj ho hm hR hc hc₁ e F Y hclose j l
  let t := h.right.tail l
  have hs (n) := cellState_supported (hν := hν) (hS := hS) (R := R) e F Y
    (a n) (Pi.single j 1) hm (h.steps n) l
  simp only [kernelAt_eq]
  exact Tracks.coefAt_limit e ht hS hj t.large hR (t.axial hν hS hp hQ) (fun n => (hs n).2)
    hc F Y hc₁ hclose

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
