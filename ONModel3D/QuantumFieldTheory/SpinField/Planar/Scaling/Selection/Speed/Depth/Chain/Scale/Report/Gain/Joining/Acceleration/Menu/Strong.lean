module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Level

/-! The strong source is supported inside each microscopic
cell before applying any scalar derivative. Every letter is
read using the same low-dimensional section. -/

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


open Support (Space)
variable {θ : Wide} {ι : Type} {l : Filter ι} {M b k : ι → ℕ}
    (s : Signal A X.F u Δ σ) (q : Room X.F u θ (X.F.ratio.val^3))

theorem strong (hs : Size X.F r j n) (hw : η.val ≤ θ.val)
    (hl : s.Leg q X.c) (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop)
    (hb : Tendsto b l atTop) (hk : Tendsto k l atTop) :
    ∃ C ≥ (1:ℝ), ∃ D : ℕ → ℝ, ∀ᶠ i in l,
      Nonempty (Column X s q hw r (M i) j n (b i) (k i) C (D (k i))) := by
  obtain ⟨C,hC,hc⟩ := balanced X s q hs hw hl hm hb hk
  obtain ⟨D,hd⟩ := s.probe_bound q r j n
  have hf := eventually_all.mpr fun a => hs.fits X.h.lower X.h.upper hm
    (X.h.fit.inner a) (X.h.fit.low a)
  refine ⟨C,hC,fun k => D k*C,?_⟩
  filter_upwards [hc,hb.eventually hd,hf] with i hi he hfit
  let y := s.reading q r (M i) j n (b i) (k i)
  obtain ⟨T,ht,hj,h⟩ := hi
  let J := (clip (r/2) r).comp (y.graph.comp T)
  let Y : Calibration.Gap.Menu A (M i) (M i-M i/2) X.m.Q :=
    { J := (lower X.F r (hs.allow X.h) hw).comp J
      probe := fun w => (y.probe w).comp T
      right := h
      inner := fun w v e => by rw [y.inside w v e] }
  refine ⟨hs,hfit,J,?_,Y,fun _ => rfl,fun w => ?_,fun f O hx z => ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg (y.graph.comp T)) (norm_clip (F := X.F) (u := u) (v := r/2) (r := r))).trans hj)
  · exact ((y.probe w).opNorm_comp_le T).trans (mul_le_mul (he (M i) (k i) w) ht (norm_nonneg T)
      ((norm_nonneg (y.probe w)).trans (he (M i) (k i) w)))
  exact s.witness q r (M i) j n (b i) (k i) f (O.comp (clip (r/2) r)) hx (T z)

theorem chosen {β : ℕ} {g : ι → ℕ} (hr : 0 < r) (hs : r ≤ 1/6)
    (hw : η.val ≤ θ.val) (hl : s.Leg q X.c) (hβ : X.F.period = width β)
    (hg : Tendsto g l atTop) (hb : Tendsto b l atTop) :
    ∃ j n, ∃ C ≥ (1:ℝ), ∃ D : ℕ → ℝ, ∀ᶠ i in l, n < g i ∧
      Nonempty (Column X s q hw r (level X β (g i)) j n (b i) (g i-n) C (D (g i-n))) := by
  obtain ⟨j,n,h⟩ := exists_size X.h.fit hr hs
  have hm : Tendsto (fun i => (width (level X β (g i)):ℝ)) l atTop :=
    (level_limit X hβ).comp hg
  obtain ⟨C,hC,D,hd⟩ := strong X s q h hw hl hm hb ((tendsto_sub_atTop_nat n).comp hg)
  exact ⟨j,n,C,hC,D,(hg.eventually (eventually_gt_atTop n)).and hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
