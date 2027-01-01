module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Pair

/-! The interior form does not depend on the two auxiliary radii. -/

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

theorem limit (f : Charts P G.vacuum U K q) (m : State G y s)
    (g : Pair P κ c b δ i o) (hd : Read.Dyadic.Detects P G.vacuum)
    (hr : Window.Room P (envelope κ) B) (hb : conjugate U B = B) (hK : Nest.Reduces u v K)
    (ht : 0 < t) (ha : Select.Aligned κ t (ball c b))
    (hx : ‖x‖ = 1) (hp : Quarter.Pairs u v x z 1) (hz : z ∈ K)
    {l : ℕ → ℝ} (hl : ∀ᶠ n in atTop, Splits P x G.vacuum κ t c b i o n (l n)) :
    Tendsto l atTop (𝓝 (innerForm P G.vacuum κ (step t) c b i o x)) := by
  have hs : ring c i o ⊆ envelope κ := sdiff_subset.trans g.room
  have hw : Window.Room P (ring c i o) B := ⟨(f.seamless.planar.isotone hs).trans hr.inside,
    hr.balls.mono fun _ hh _ h => hh _ (closure_mono hs h)⟩
  obtain ⟨d,hs',h⟩ := Signal.schedule f hw u v hb hK (Gap.nonempty g) hd ht g.target.ratio ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hh : Signal.Forecast P G.vacuum U K u v κ t (ball c b) (ring c i o) N d := hN
  obtain ⟨C,_,hC⟩ := Refinement.length_exists (Circles.ball c g.target.positive)
  have h₁ : Window.Series P x G.vacuum κ (step t) (ball c b) (ring c i o)
      (fun n => l n - front P x G.vacuum c b i o) := hl
  have h₂ := (hh.limit m hC hd hw.inside hs' hp hx hz h₁).const_add (front P x G.vacuum c b i o)
  rw [innerForm,Window.form,Window.mass_unit hx]
  exact h₂.congr fun _ => add_sub_cancel ..

theorem agree (f : Charts P G.vacuum U K q) (m : State G y s) (hy : ‖y‖ = 1)
    (ho : Reading.Ordinary P y G.vacuum κ)
    (g : Pair P κ c b δ i o) (g' : Pair P κ c b δ' i' o')
    (hd : Read.Dyadic.Detects P G.vacuum) (k : Rail.Rings P G.vacuum)
    (hr : Window.Room P (envelope κ) B) (hb : conjugate U B = B) (hK : Nest.Reduces u v K)
    (ht : 0 < t) (ha : Select.Aligned κ t (ball c b))
    (hx : ‖x‖ = 1) (hp : Quarter.Pairs u v x z 1) (hz : z ∈ K) :
    innerForm P G.vacuum κ (step t) c b i o x = innerForm P G.vacuum κ (step t) c b i' o' x := by
  obtain ⟨_,hl⟩ := joint m f.vacuum hy ho g g' hd k hr ht hx hp
  exact tendsto_nhds_unique (limit f m g hd hr hb hK ht ha hx hp hz (hl.mono fun _ h => h.1))
    (limit f m g' hd hr hb hK ht ha hx hp hz (hl.mono fun _ h => h.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest
end
