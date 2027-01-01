module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Input.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Input.Row
import Mathlib.Tactic.Positivity

/-! A common magnetic coefficient, local approximants and the two actual values at all selected radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Input


open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores live mem_live live_algebra)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (FiniteInfo Apart anti)
open Cap.Window (Fixture Measurement ring read middle front innerForm)
open Cap.Reservoir (Charts)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {E T V : Set ℂ} {D : ι → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {x y z Ω : H} {B : VonNeumannAlgebra H} {U : Motion H}
    {f l : Finset (Finset ι) → ℝ}
    {K : Submodule ℂ H} {q κ a b s t C δ i o δ' i' o' : ℝ} {c : ℂ}

open UniqueCFT.Modular (Cyclic)
open Cap.Window (outerForm)
open Refined.Surface (one)

def Disk (M : Set ℂ → VonNeumannAlgebra H) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (x Ω : H) (κ t : ℝ) (c : ℂ) (b : ℝ) :=
  ∃ (u : Cyclic (M (ball 0 6)) Ω) (v : Cyclic (M (ball 0 6)).commutant Ω) (w : H),
    Quest.Common M K u v κ t c b w ∧ Quest.Approached M K u v c b w ∧
    (∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ i o, Pair M κ c b δ i o) ∧
    ∀ {δ i o : ℝ}, Pair M κ c b δ i o →
      innerForm M Ω κ (step t) c b i o x = one M x Ω κ (step t) (ball c b) ∧
      outerForm M Ω κ (step t) c b i o x =
        other (M (ball c b)) x Ω (one M x Ω κ (step t) (ball c b)) ∧
      (∀ r > o, Signal.Present K (M (ball c r)) Ω (innerForm M Ω κ (step t) c b i o)) ∧
      (∀ r : ℝ, 0 < r → r < i →
        Signal.Present K (M (ball c r)).commutant Ω (outerForm M Ω κ (step t) c b i o))

local notation "P" => placed (planeNet G.net) s

theorem disk [K.HasOrthogonalProjection] [TopologicalSpace.SeparableSpace H]
    (f : Charts P G.vacuum U K q) (m : State G y s) (hy : ‖y‖ = 1)
    (ho : Reading.Ordinary P y G.vacuum κ)
    (hd : Read.Dyadic.Detects P G.vacuum) (k : Rail.Rings P G.vacuum)
    (hc : ∀ R : ℝ, 0 < R → ∀ (u : Cyclic (planeNet G.net (ball 0 R)) G.vacuum)
      (v : Cyclic (planeNet G.net (ball 0 R)).commutant G.vacuum), Quest.Complete u v K)
    (ht : 0 < t) (ha : Select.Aligned κ t (ball c b))
    (hj : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ i o, Pair P κ c b δ i o)
    (he : Dyadic.Decay P y G.vacuum) :
    Disk P K y G.vacuum κ t c b := by
  obtain ⟨δ,i,o,g⟩ := hj.exists
  obtain ⟨_,_,_,_,_,_,_,⟨p⟩⟩ := f.all 0 6 (by norm_num)
  let u := p.base.cyclic
  let v := p.base.dual
  have hK := Nest.reduces f 0 (by norm_num : (0:ℝ)<6) u v
  have hC : ∀ (u : Cyclic (P (ball 0 6)) G.vacuum)
      (v : Cyclic (P (ball 0 6)).commutant G.vacuum), Quest.Complete u v K := by
    rw [Scalar.position m.scale,smul_zero]
    exact hc _ (mul_pos m.scale (by norm_num))
  have hr := Quest.room f.seamless g.target.ratio
  obtain ⟨w,hw⟩ := Quest.common f m hy ho g hd k hr (f.motion _) hK ht ha
  refine ⟨u,v,w,hw,Quest.local_limit f m hy ho hd k hK (hC u v) hw ht ha hr hj,hj,?_⟩
  intro δ i o j
  have hs := Signal.sides f k hd m hy ho j ht ha
  obtain ⟨J,hJ,hj'⟩ := ha
  obtain ⟨hi,he'⟩ := Window.readings m f.vacuum hy ho j (Dyadic.tends ht)
    (Dyadic.budget he ht j.target.ratio hJ hj')
  refine ⟨?_,?_,hs⟩
  · rw [innerForm,Window.form,Window.mass_unit hy]
    exact hi.symm
  rw [outerForm,Window.form,Window.mass_unit hy]
  exact he'.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Input
end
