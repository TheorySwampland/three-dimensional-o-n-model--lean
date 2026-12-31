module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Projection

/-! The finite menu tends on its low coordinates to the
dilated template. The placement mesh, the incoming letters and
the depth of compression may all vary independently. -/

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
local notation "K" => normalizedKernel Q


variable {ι : Type} {l : Filter ι} {M b k : ι → ℕ}

theorem pure_limit (hs : Size X.F r j n) (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop)
    (x : κ → ℝ) :
    Tendsto (fun i => X.m.Q (graph X.h r (M i) j n (pure X.h X.c j n Δ) x)) l
      (𝓝 (target X j x)) := by
  have hu := bend_table (Δ := Δ) hm hs.positive
    ⟨(scale X.F j).property,Slot.scale_le_one X.F j⟩ (insert_clean X x)
  have ht := (X.m.π.continuous.tendsto _).comp (Graph.state_limit X.valid.geometry hu)
  rw [← projected X]
  refine ht.congr' ?_
  have hf := eventually_all.mpr fun a => hs.fits X.h.lower X.h.upper hm
    (X.h.fit.inner a) (X.h.fit.low a)
  filter_upwards [hf,hu.eventually Set.Subset.rfl Graph.open_inner,hm.eventually_ge_atTop 17]
    with i hi he hg
  have h8 : 8 ≤ M i := by
    have : 17 ≤ width (M i) := by exact_mod_cast hg
    unfold width at this
    omega
  exact ((model X).evaluate (related X hs h8 hi x) (.inside he)).symm

variable (s : Signal A X.F u Δ σ)

theorem reading_limit (hs : Size X.F r j n) (hl : s.Leg X.h X.c)
    (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop)
    (hb : Tendsto b l atTop) (hk : Tendsto k l atTop) (x : κ → ℝ) :
    Tendsto (fun i => X.m.Q ((s.reading X.h r (M i) j n (b i) (k i)).graph x)) l
      (𝓝 (target X j x)) := by
  have hv := s.vector_limit X.h X.c hb hk hl j n
  have ht := (X.m.Q.continuous.tendsto _).comp (graph_limit X.h M r j n hv x)
  have hu := ht.add (pure_limit X hs hm x)
  simp only [Function.comp_apply,map_zero,map_sub,sub_add_cancel,zero_add] at hu
  exact hu

theorem uniform (hs : Size X.F r j n) (hl : s.Leg X.h X.c)
    (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop)
    (hb : Tendsto b l atTop) (hk : Tendsto k l atTop) :
    ∃ C ≥ (1:ℝ), ∀ᶠ i in l, let Y := s.reading X.h r (M i) j n (b i) (k i)
      ∃ T : L →L[ℝ] (κ → ℝ), ∃ h : ∀ x, X.m.Q (Y.graph (T x)) = x,
        ‖T‖ ≤ C ∧ ‖(Y.normalized T h).J‖ ≤ C := by
  let Y := fun i => s.reading X.h r (M i) j n (b i) (k i)
  obtain ⟨D,hD,hd⟩ := graph_bounded X.h M r j n (s.vector_limit X.h X.c hb hk hl j n)
  obtain ⟨C,_,hc⟩ := normalize (Q := X.m.Q) Y (onto X j)
    (reading_limit X s hs hl hm hb hk) hD hd
  refine ⟨max 1 (max C (D*C)),le_max_left _ _,?_⟩
  filter_upwards [hc] with i hi
  obtain ⟨T,h,ht,hj⟩ := hi
  exact ⟨T,h,ht.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hj.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
