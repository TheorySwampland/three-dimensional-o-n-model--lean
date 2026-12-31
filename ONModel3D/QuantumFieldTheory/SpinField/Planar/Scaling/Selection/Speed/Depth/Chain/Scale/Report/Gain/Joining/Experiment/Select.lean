module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Axis

/-! Choose the profile on the specified windows. For indices outside the
eventual set, a window of the requested size supplies a valid default. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter Finset MeasureTheory Reference Carrier
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (one grouped combine extent power)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m n L : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : Tier.Route B (Word B m)}
    {κ η : ℝ}

open Carrier.Spin.Drive (Spans)

variable {ι : Type} {l : Filter ℕ} {F : Filter ι} {a K : ι → ℕ}
    {p : ℕ → Letters B} {P : ∀ i, Sensor B 0 (Chain.radius m L i)}

namespace Profile

def Aligned (p : ℕ → Letters B) (P : ∀ i, Sensor B 0 (Chain.radius m L i))
    {k : ℕ} (x : Profile ν r κ η k) (i n : ℕ) : Prop :=
  x.height = n ∧ x.scale = Chain.radius m L i ∧ x.sensor.read = (P i).read ∧
    x.origin = p i ∧ x.law = p (i+(k+1))

theorem select [F.NeBot] (h : Spans l F a K) (hK : Tendsto K F atTop)
    (hr : ∀ᶠ i in l, Reported ν (p i) (P i) κ η)
    (hs : ∀ᶠ i in l, P (i+1) = Tier.coarse (grouped (P i) m) r.kernel ∧
      r.Valid (grouped (P i) m) η)
    (b k t : ι → ℕ) (hk : ∀ u, k u < t u) (ht : ∀ᶠ u in F, b u+t u ≤ 3*K u+1) :
    ∃ x : ∀ u, Profile ν r κ η (k u),
      (∀ u, ∃ i, Aligned p P (x u) i (t u)) ∧
      ∀ᶠ u in F, Aligned p P (x u) (a u+b u) (t u) := by
  have hu : ∀ᶠ u in F, ∀ i n : ℕ, i+n ≤ 3*K u+1 →
      ∀ j < n, ∃ x : Profile ν r κ η j, Aligned p P x (a u+i) n := by
    filter_upwards [reports h hr hs] with u ha
    intro i n hn j hj
    have hv := ha i n hn
    refine ⟨⟨_,P (a u+i),_,n,hj,hv.1,_,hv.2 j hj⟩,rfl,rfl,rfl,rfl,?_⟩
    change p (a u+(i+j+1)) = p (a u+i+(j+1))
    rw [add_assoc (a u) i,← add_assoc i j]
  have h₀ (u : ι) : ∃ x : Profile ν r κ η (k u), ∃ i, Aligned p P x i (t u) := by
    obtain ⟨v,hv,hv'⟩ := (hu.and (hK.eventually (eventually_ge_atTop (t u)))).exists
    obtain ⟨x,hx⟩ := hv 0 (t u) (by omega) _ (hk u)
    exact ⟨x,_,hx⟩
  let ok := fun u => ∃ x : Profile ν r κ η (k u), Aligned p P x (a u+b u) (t u)
  have hx (u : ι) : ∃ x : Profile ν r κ η (k u),
      (∃ i, Aligned p P x i (t u)) ∧ (ok u → Aligned p P x (a u+b u) (t u)) := by
    by_cases e : ok u
    · obtain ⟨x,hx⟩ := e
      exact ⟨x,⟨_,hx⟩,fun _ => hx⟩
    obtain ⟨x,hx⟩ := h₀ u
    exact ⟨x,hx,fun h => (e h).elim⟩
  choose x hx using hx
  refine ⟨x,fun u => (hx u).1,?_⟩
  filter_upwards [hu,ht] with u ha hb
  exact (hx u).2 (ha _ _ hb _ (hk u))

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
