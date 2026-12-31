module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Positive

/-! Use the period of the measured template and the same
block depth for both the menu and the child array. Compression
runs up to a fixed number of steps below that depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

variable {A : Type} [Fintype A] {Δ σ : ℝ}

open Recovery.Letter (Word)
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Mobius.Table (Clean state stretch)
open Mobius (Inner)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    {p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "L" => low Q Δ p


variable {β N e : ℕ} {C : ℝ} {D : ℕ → ℝ} (s : Signal A X.F u Δ σ)

theorem level_limit (hβ : X.F.period = width β) :
    Tendsto (fun e => (width (level X β e):ℝ)) atTop atTop := by
  refine (tendsto_pow_atTop_atTop_of_one_lt X.large).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with e he using (level_eq X hβ he).symm

structure Chosen (r : ℝ) (β j n e b : ℕ) (C : ℝ) (D : ℕ → ℝ) where
  size : Size X.F r j n
  depth : n < e
  fits : ∀ a, Fits X.F u r (level X β e) j n (X.F.ends.inner a)
  Y : Calibration.Gap.Menu A (level X β e) (level X β e - level X β e / 2) X.m.Q
  column : ‖Y.J‖ ≤ C
  probe : ∀ w, ‖Y.probe w‖ ≤ D (e-n)
  test : ∀ f O, Tests X s r (level X β e) j n b (e-n) f O →
    ∀ x, ∑ w, f w * Y.probe w x = O (Y.J x)

theorem choose {ι : Type} {l : Filter ι} {g b : ι → ℕ}
    (hs : Size X.F r j n) (hl : s.Leg X.h X.c) (hβ : X.F.period = width β)
    (hg : Tendsto g l atTop) (hb : Tendsto b l atTop) :
    ∃ C ≥ (1:ℝ), ∃ D : ℕ → ℝ, ∀ᶠ i in l,
      Nonempty (Chosen X s r β j n (g i) (b i) C D) := by
  have hm : Tendsto (fun i => (width (level X β (g i)):ℝ)) l atTop :=
    (level_limit X hβ).comp hg
  obtain ⟨C,hC,D,hh⟩ := physical X s hs hl hm hb ((tendsto_sub_atTop_nat n).comp hg)
  refine ⟨C,hC,D,?_⟩
  have hf := eventually_all.mpr fun a => hs.fits X.h.lower X.h.upper hm
    (X.h.fit.inner a) (X.h.fit.low a)
  filter_upwards [hh,hf,hg.eventually (eventually_gt_atTop n)] with i hi he hn
  obtain ⟨Y,hJ,hy,ht⟩ := hi
  exact ⟨hs,hn,he,Y,hJ,hy,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
