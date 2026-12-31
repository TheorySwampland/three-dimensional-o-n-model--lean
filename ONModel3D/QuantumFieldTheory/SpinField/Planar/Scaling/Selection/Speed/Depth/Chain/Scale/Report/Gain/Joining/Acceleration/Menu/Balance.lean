module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Limit
import Mathlib.Tactic.Positivity

/-! Normalize the actual selected graph before the first
insertion. The low map acts only after changing to the tower
price, so no comparison of inverse infinite series is needed. -/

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

theorem strong_limit (hs : Size X.F r j n) (hw : η.val ≤ θ.val)
    (hl : s.Leg q X.c) (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop)
    (hb : Tendsto b l atTop) (hk : Tendsto k l atTop) (x : κ → ℝ) :
    Tendsto (fun i => X.m.Q (changePrice hs X.h hw
      ((s.reading q r (M i) j n (b i) (k i)).graph x))) l (𝓝 (target X j x)) := by
  let R := X.m.Q.comp (changePrice hs X.h hw)
  have hv := s.vector_limit q X.c hb hk hl j n
  have ht := (R.continuous.tendsto _).comp (graph_limit q M r j n hv x)
  have hu := ht.add (pure_limit X hs hm x)
  simp only [R,Function.comp_apply,ContinuousLinearMap.comp_apply,map_zero,map_sub,
    graph_price hs X.h q hw,sub_add_cancel,zero_add] at hu
  exact hu

theorem balanced (hs : Size X.F r j n) (hw : η.val ≤ θ.val)
    (hl : s.Leg q X.c) (hm : Tendsto (fun i => (width (M i):ℝ)) l atTop)
    (hb : Tendsto b l atTop) (hk : Tendsto k l atTop) :
    ∃ C ≥ (1:ℝ), ∀ᶠ i in l,
      let Y := s.reading q r (M i) j n (b i) (k i)
      ∃ T : L →L[ℝ] (κ → ℝ), ‖T‖ ≤ C ∧ ‖Y.graph.comp T‖ ≤ C ∧
        ∀ x, X.m.Q (changePrice hs X.h hw (Y.graph (T x))) = x := by
  let Y := fun i => s.reading q r (M i) j n (b i) (k i)
  let R := X.m.Q.comp (changePrice hs X.h hw)
  obtain ⟨D,hD,hd⟩ := graph_bounded q M r j n (s.vector_limit q X.c hb hk hl j n)
  obtain ⟨C,_,hc⟩ := normalize (Q := R) Y (onto X j)
    (strong_limit X s q hs hw hl hm hb hk) hD hd
  refine ⟨max 1 (max C (D*C)),le_max_left _ _,?_⟩
  filter_upwards [hc] with i hi
  obtain ⟨T,h,ht,hj⟩ := hi
  exact ⟨T,ht.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hj.trans ((le_max_right _ _).trans (le_max_right _ _)),h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
