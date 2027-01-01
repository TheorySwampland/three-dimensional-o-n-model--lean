module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Field

/-! Across the final interface only true pixel edges can be open.
Each such edge is resolved by the original active-query test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Issue (source)
open Raw (Draw Weight Evidence)
open Layer.Sensor (board pins)
open Spot (panel station)
open Recovery.Letter (Word)
open Frontier.Letter.Physical (extract)
open March (Zone Legal Inside Closed)

variable {m n ℓ v R d : ℕ} {L : Layout m} {o : Space}
    {σ : Layer.Sensor L} {g : Scene L ℓ 0 v R o σ}
    {B U : Type} {b : U → B} {s : List (History.Stage (Word B m × U))}
    {mask : Issue L s.length → Prop}
    {D : Frontier.Layout (Query L s.length ℓ 0 v R o)}
    {Z : Zone (g.mesh mask).balls}
    {F J : Evidence (L.State B U)} {l r : ℝ}
    {u : Query L s.length ℓ 0 v R o}
    {h : Sweep.State (Query L s.length ℓ 0 v R o)}
    {i : L.Index}

variable (A : Scene.Arena g mask Z 0)

theorem cover (hv : Visible g J F) (hx : ∀ p, dist Z.z p ≤ l → Inside Z h p) :
    (place A b).Cover h F := by
  constructor
  · intro i j hj hc x y hxy _
    have hi : ¬ Inside Z h (field Z i) := by
      intro hi
      have hl := low hi
      rcases i with p|z
      · exact (notMem_empty j hj).elim
      exact (Nat.not_succ_le_zero _ hl).elim
    have hu : Inside Z h (field Z j) := by
      by_contra hn
      exact hc (iff_of_false hi hn)
    apply Layer.Sensor.label.mpr
    exact Frontier.Letter.Physical.common (equal A hv hu hxy.2)
  have hg : g.Holds (s := s) mask b Z 0 l F := by
    intro u hl hu
    rcases u with ⟨p|⟨z,a⟩,h⟩
    · exact (hu (A.pixels _ _)).elim
    exact (Nat.not_succ_le_zero _ hl).elim
  intro i j hj hc x y hxy hn
  exact A.cover_raw (M := place A b) (fun _ => rfl) hg hx (fun _ hi => near hi)
    rfl hj hc hxy hn

theorem align {a x y : Draw L.region (L.State B U)} (hv : Visible g J F)
    (hx : J.same a x) (hy : F.same a y) :
    Raw.Exchange.Aligned J F x y ((place A b).raw h) := by
  have hp (j : ↥L.region) (hj : j.val ∈ (place A b).raw h) (he : j.val ∈ J.pins) :
      j.val ∈ F.pins := by
    have hi : Inside Z h (loc m ℓ 0 j.val) := ((place A b).spin_mem j.property).mp hj
    obtain ⟨p,hp,ht⟩ := A.pixel_at (hi.1.le.trans (le_add_of_nonneg_right (tick_pos ..).le))
    exact hv.pinned p hp ⟨j.val,ht,he⟩ ht
  exact ⟨fun j hj => ⟨hp j hj,fun he => hv.adds.pins he⟩,
    fun j hj he => (hx.1 j he).symm.trans (hy.1 j (hp j hj he))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
