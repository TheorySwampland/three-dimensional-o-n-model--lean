module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Heat.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer

/-! Physical preparation of signed observations after deletion inside
a remote wall. A positive heat interval is reserved at the beginning
of the argument and restored using the lattice transfer step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Filter MeasureTheory StatisticalMechanics NonGaussian Stress.Fixed
open Stiffness.Markov (reindex)
open Recovery.Plane (face)
open Equator.Loop.Time.Light
open Equator.Plane (layer block block_mono)
open Equator.Plane.Bridge (Config Row hit)
open scoped Topology Real Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config}

set_option maxHeartbeats 1000000 in
/-- The signed plane forecast is represented by a vector in the
physical vacuum sector at every limiting nested mesh. -/
theorem prepare {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {t : ℕ → ℝ} {r h : ℕ → ℕ} {R u : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (hu : (U : Filter ℕ) ≤ atTop)
    (ht : Tendsto t U atTop) (hr : Tendsto r atTop atTop)
    (hR : 0 < R)
    (har : Tendsto (fun i => Real.exp (-(t i)) * (r i : ℝ)) atTop (𝓝 R))
    (hu₀ : 4096 < u)
    (hhr : Tendsto (fun i => (h i : ℝ) / (r i : ℝ)) atTop (𝓝 u))
    (v : Ultra.sections (Plane.family ν)) (F : ℕ → Observable) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ᶠ i in atTop, IsBoundedObservable (F i) ∧ DependsOn (F i) (box (128*r i+1) : Set Site) ∧
      (∀ σ, |F i σ| ≤ D) ∧
      (⇑(v.val i).val =ᵐ[ν.toMeasure] fun σ =>
        (ν.toMeasure[(Deletion.normalized ν (64*r i) * F i) ∘ reindex (turn (h i)) | face] σ : ℂ))) :
    ∃ y, Plane.toWhole hν hW ht y = Ultra.vector U v := by
  refine signed hν hW hu ht r h ?_ v F hD hv
  intro G hG
  let p (i : ℕ) := h i - 2*Plane.count t R i
  let X (i : ℕ) := Deletion.normalized ν (64*r i) * G i
  obtain ⟨hp,hwide,hscale⟩ := scale hR har hu₀ hhr hr
  obtain ⟨x,B,hB,hx,hrow⟩ := truncated_sequence hν hr hp (hwide.mono fun _ h => h.1) G hG
  refine shifted hν hW ht x ?_ hR p h X ?_
  · intro ε hε
    obtain ⟨K,L,hrange⟩ := hrow (ε/2) (half_pos hε)
    obtain ⟨D',hD',hbox⟩ := hscale K L
    refine ⟨B,hB,D',hD',Eventually.filter_mono hu ?_⟩
    filter_upwards [hrange,hbox] with i hi hbi
    obtain ⟨hpos,hdens,hmat⟩ := hi
    refine ⟨L*(K*p i),hbi,?_⟩
    have hm := transfer hν (x.val i) hpos hdens (layer (L*(K*p i))) hB.le (half_pos hε) hmat i
    rw [add_halves] at hm
    filter_upwards [hm] with n hn
    filter_upwards [hn] with k hk
    obtain ⟨hd,T,hT,herr⟩ := hk
    exact ⟨hd,T,hT,herr⟩
  · filter_upwards [hx,hwide] with i hxi hi
    obtain ⟨hX,hdep,he⟩ := hxi
    exact ⟨hX,hdep,he,hi.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
