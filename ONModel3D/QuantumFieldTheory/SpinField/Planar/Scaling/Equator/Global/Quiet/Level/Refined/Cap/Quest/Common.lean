module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Value

/-! The unique coefficient in the enclosing chart is read by every admissible pair of auxiliary circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest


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

open scoped Classical
local notation "P" => placed (planeNet G.net) s
variable [TopologicalSpace.SeparableSpace H]
    {u : Cyclic B G.vacuum} {v : Cyclic B.commutant G.vacuum}

variable [K.HasOrthogonalProjection]

structure Common (M : Set ℂ → VonNeumannAlgebra H) (K : Submodule ℂ H)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (κ t : ℝ) (c : ℂ) (b : ℝ) (w : H) : Prop where
  sector : w ∈ K
  reads : ∀ {δ i o : ℝ}, Pair M κ c b δ i o →
    Value u v K (innerForm M Ω κ (step t) c b i o) w

theorem common (f : Charts P G.vacuum U K q) (m : State G y s) (hy : ‖y‖ = 1)
    (ho : Reading.Ordinary P y G.vacuum κ)
    (g : Pair P κ c b δ i o)
    (hd : Read.Dyadic.Detects P G.vacuum) (k : Rail.Rings P G.vacuum)
    (hr : Window.Room P (envelope κ) B) (hb : conjugate U B = B) (hK : Nest.Reduces u v K)
    (ht : 0 < t) (ha : Select.Aligned κ t (ball c b)) :
    ∃ w, Common P K u v κ t c b w := by
  obtain ⟨l,_⟩ := Local.ladder m g
  have p := Window.paid m f.vacuum hy ho g
  have hk := k c i b o g.cuts.pos g.cuts.lower g.cuts.upper
  have hs : ring c i o ⊆ envelope κ := sdiff_subset.trans g.room
  have hw : Window.Room P (ring c i o) B := ⟨(f.seamless.planar.isotone hs).trans hr.inside,
    hr.balls.mono fun _ hh _ h => hh _ (closure_mono hs h)⟩
  obtain ⟨w,Z,hz⟩ := Signal.form f hw u v hb hd m hy ho g ht ha l p
    ((f.seamless.planar.isotone g.room).trans hr.inside)
    (f.seamless.planar.isotone (empty_subset _)) (f.seamless.planar.locality (by simp))
    hk.1 (f.motion _) (f.motion _) (f.motion _) hK
  refine ⟨K.starProjection w,K.starProjection_apply_mem _,?_⟩
  intro δ' i' o' g' x a hp hx h
  rw [tested h,hz.reads x a hp hx h,← agree f m hy ho g g' hd k hr hb hK ht ha hx hp h]
  rfl

theorem common_limit {w : H} (f : Charts P G.vacuum U K q)
    (m : State G y s) (hy : ‖y‖ = 1) (ho : Reading.Ordinary P y G.vacuum κ)
    (hd : Read.Dyadic.Detects P G.vacuum) (k : Rail.Rings P G.vacuum)
    (hK : Nest.Reduces u v K) (hc : Complete u v K) (hw : Common P K u v κ t c b w)
    (ht : 0 < t) (ha : Select.Aligned κ t (ball c b))
    (g : Pair P κ c b δ i o) {R : ℝ} (hR : o < R) (hi : P (ball c R) ≤ B)
    (r : Cyclic (P (ball c R)) G.vacuum)
    (r' : Cyclic (P (ball c R)).commutant G.vacuum) :
    ∃ z Z, Signal.Represents r r' K (innerForm P G.vacuum κ (step t) c b i o) z Z ∧
      Tendsto (fun n => K.starProjection (Quarter.test u v (Z n).val (Real.pi/2))) atTop (𝓝 w) := by
  obtain ⟨z,Z,hz⟩ := (Signal.sides f k hd m hy ho g ht ha).1 R hR r r'
  exact ⟨z,Z,hz,lift hz hi (Nest.reduces f c ((g.target.positive.trans g.cuts.upper).trans hR) r r')
    hK hc (hw.reads g) hw.sector⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest
end
