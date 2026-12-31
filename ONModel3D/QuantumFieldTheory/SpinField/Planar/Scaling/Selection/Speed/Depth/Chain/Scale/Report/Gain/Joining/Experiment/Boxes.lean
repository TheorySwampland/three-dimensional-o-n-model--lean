module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Expanded

/-! The depth needed for a fixed annular test may depend on the number
of priced cells. The accepted axis segment must cover all those lower rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : ι → Sample A m}
    {K : ι → ℕ → Site → Word A m → Law A}

namespace Profile

structure Ready (a : Sample A m) (c : Profile ν r κ η a.depth) (i N : ℕ) : Prop where
  localBox : Local a c N
  height : a.depth+1+i ≤ c.height
  area : a.layout.Area i N

def Span (u : ι → Sample A m) (y : ∀ j, Profile ν r κ η (u j).depth)
    (l : Filter ι) : Prop :=
  ∀ i, ∀ᶠ j in l, (u j).depth+1+i ≤ (y j).height

def DeepEnough (u : ι → Sample A m) (l : Filter ι) : Prop :=
  ∀ D : ℕ → ℕ, ∀ᶠ j in l, D (u j).layout.leaf.card ≤ (u j).depth

structure Boxes (u : ι → Sample A m) (y : ∀ j, Profile ν r κ η (u j).depth)
    (l : Filter ι) : Prop where
  ready : ∀ i N, ∀ᶠ j in l, Ready (u j) (y j) i N
  deep : DeepEnough u l

theorem Ready.expanded {a : Sample A m} {c : Profile ν r κ η a.depth}
    (h : Ready a c i N) : (a.layout.grow (a.depth+1)).Area (a.depth+1+i) N :=
  a.layout.grow_area h.area _

variable {y : ∀ j, Profile ν r κ η (u j).depth}

theorem Boxes.expands (h : Boxes u y l) (hν : IsFreeBoundaryState betaChi ν)
    (K : ι → ℕ → Site → Word A m → Law A) :
    (Sample.family r.kernel u hν K).Expands l :=
  ⟨fun n => (h.ready 0 n).mono fun _ hh => hh.localBox.inside,
    fun i n => (h.ready (i+1) n).mono fun _ hh => hh.area.1⟩

theorem Boxes.chart (h : Boxes u y l) : CentralChart u y l :=
  fun n => (h.ready 0 n).mono fun _ hh => hh.localBox

theorem boxes (h : CentralChart u y l) (hr : Span u y l) (hd : DeepEnough u l)
    (he : ∀ i n, ∀ᶠ j in l, (u j).layout.Around i n) : Boxes u y l := by
  have ha (i n : ℕ) : ∀ᶠ j in l, (u j).layout.Area i n := by
    induction i generalizing n with
    | zero => exact (h n).mono fun _ hx => hx.inside
    | succ i ih => exact (he i n).and (ih _)
  refine ⟨fun i n => ?_,hd⟩
  filter_upwards [h n,hr i,ha i n] with j hj h₀ h₁
  exact ⟨hj,h₀,h₁⟩

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem deep_enough {u : ℕ × ℕ → Sample A m}
    (hs : ∀ᶠ n in atTop, ∃ N, ∀ᶠ j in atTop, (u (n,j)).layout.leaf.card = N)
    (hd : ∀ᶠ n in atTop, Tendsto (fun j => (u (n,j)).depth) atTop atTop) :
    DeepEnough u (atTop.curry atTop) := by
  intro D
  change ∀ᶠ n in atTop, ∀ᶠ j in atTop, D (u (n,j)).layout.leaf.card ≤ (u (n,j)).depth
  filter_upwards [hs,hd] with n hn ht
  obtain ⟨N,hN⟩ := hn
  filter_upwards [hN,ht.eventually (eventually_ge_atTop (D N))] with j hj hh
  rwa [hj]

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
