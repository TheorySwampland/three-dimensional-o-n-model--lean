module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.PhysicalMass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.RingLaw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Admissible

/-! Along a repeated physical reader, insert the actual tree
iteration as the annular channel. The original translated cells
witness both physical locality constraints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Recovery.Layer.Band (domain)
open StatisticalMechanics (move shift)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open scoped Classical

variable {A : Type} [Fintype A] {m g H L : ℕ} {K : Channel (width m) A}
    {w : List Signal.Mark}
local notation "Y" => shell m g H

open MeasureTheory NonGaussian
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Letter.Restart (Repeated)

local notation "Spin" => SpinConfiguration 2
variable (P : Recovery.Letter.Sensor A 0 L) (a : Signal.Mark)

open Recovery.Layer.Band.Tree (iterate)
open Meet.Terminal (rule)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : ProbabilityMeasure Spin} {δ : ℝ} {k D : ℕ}
    {f : Index w → Spin → ℝ}

def LocalLegs (m g H L : ℕ) (w : List Signal.Mark) (f : Index w → Spin → ℝ) :=
  ∀ i, DependsOn (f i) (region 0 L (district m g H (w.get i) (H/2)) : Set Site)

set_option maxHeartbeats 1000000 in
theorem localize (hν : IsFreeBoundaryState betaChi μ) (hc : Meet.Mixing.Interior K)
    (hb : 1 < width m) (hg : 0 < g) (ha : Admissible m g k D H w)
    (hr : Repeated L P.read) (hf : LocalLegs m g H L w f) (i : Index w)
    (hq : (iterate (rule hc) P (Y (w.get i)).1).output.Small H (domain H) δ) :
    Localized K Y w (reader P) μ i f (H/2) H δ := by
  let a := w.get i
  let t := (Y a).1
  let u := ancestor m (t+1) a.1
  let z := hub m g H a
  let Q := (iterate (rule hc) P t).output
  have hd := fun i => (ha.2.2.2 i).1
  have hs := ha.2.2.1
  refine ⟨0,combine (blocks m g H a) L,Q,position u H,pull L z,pull_preserves hν L z,
    ?_,hq,pull_inside a (hf i),?_,?_⟩
  · intro o σ
    exact (given_panel (reader P) (pull L z σ) hc P σ w i (pull_read P hr z · σ) o).symm
  · intro j hj
    apply pull_outside a
    refine (hf j).mono (fun b h => ?_)
    exact fun hh => disjoint_left.mp (district_apart hb hg ha.2.1 hd hs hj)
      (Block.mem_region.mp hh) (district_mono _ _ _ _ (Nat.div_le_self _ _) (Block.mem_region.mp h))
  intro j hj x hx
  apply pull_outside a (f := fun σ => P.read σ x)
  intro σ τ h
  ext y
  refine P.support x y fun v hv => h v (fun he => ?_)
  have hv' := Block.mem_tile.mp hv
  have hn := Block.mem_region.mp he
  rw [hv'] at hn
  exact inputs_apart hb hg ha.2.1 hd hs hc hj hx hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
