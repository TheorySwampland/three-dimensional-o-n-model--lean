module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Finance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.History

/-! For a fixed chart the screened source, the projected letter prices and the common positive cylinder floor hold on one tail of the sample filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory Reference StatisticalMechanics NonGaussian
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Joining
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open History (Stage Disclosure)
open Carrier
open Experiment (Sample Profile Layout)
open Shield.Lattice (Menu)
open Shield.Frontier.Letter.Physical.TreeLaw (Rules)
open Shield.Raw.Gate (floorAt floorAt_pos minimum_list Financed)
open Shield.Cascade.Placement (rate shell)
open Passage.Cover (Canonical)
open scoped Classical Topology

variable {I B U ι : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {m n i₀ N j₀ j L₀ : ℕ} {l : Filter ι} [l.NeBot]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b₀ : U → B}
    {G : Balance.Book (Word B m) U} {τ : Balance.Track B ρ J b₀ G}
    {s : List (Stage (Word B m × U))} {η χ c₀ t H θ δ : ℝ}
    {g : Menu ν m s.length η χ c₀} {a : ι → Sample B m} {K : ι → Rules B m}
    {x : ∀ y, Profile ν ρ δ η (a y).depth}
    {β : Group3 →* Equiv.Perm B} {K₁ : Channel (width m) B}
    {hc : Meet.Mixing.Interior K₁} {κ₀ κ₁ ε d₀ E H₀ : ℝ}
    {z : Calibration.Series β hc N H₀} {p₀ : Letters (Word B m)}

def Quotes (a : ι → Sample B m) (l : Filter ι) (hν : IsFreeBoundaryState betaChi ν)
    (τ : Balance.Track B ρ J b₀ G) (K : ι → Rules B m) (H t θ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] {p : I → Spot} {d : I → ℕ} {n : ℕ}
    (c : Chart m n H t p d), Wide p → ∀ i₀ : ℕ, ∀ᶠ y in l,
      let w := (a y).restart ρ.kernel (K y)
      Chart.Trails.Quoted (L := w.layout) c (w.volume τ (a y).prices hν).weight b₀ w.depth i₀ θ

set_option maxHeartbeats 1900000 in
theorem fixed_chart (h : Scheme g H t θ) (hd : Disclosure (b₀ ∘ Prod.snd) s)
    (hs : Canonical B ρ J s)
    (hA : g.Available (s := s) a x l hν τ K)
    (hq : Quotes a l hν τ K H t θ)
    (hw : Experiment.Supply l (Sample.family ρ.kernel a hν K) τ z s j₀ j L₀ κ₀ κ₁ ε d₀ E p₀)
    [Fintype I] [Nonempty I] {p : I → Spot} {d : I → ℕ}
    (c : Chart m n H t p d) (hp : Wide p) (i₀ : ℕ) :
    ∀ᶠ y in l, Financed ((Sample.family ρ.kernel a hν K).volume τ y) i₀ n (annuli p t d)
      (floorAt κ₁ (Chart.capacity m H)) (t^(-(24:ℝ))) (charge p d t 1) := by
  obtain ⟨z₀,hz⟩ := c.covers h.large
  have h₁ := eventually_all.mpr fun i => hA (c.level i₀ i) (c.z i) (4*c.u i) (h.raw_minimum c i)
  have h₂ := minimum_list hw (T := fun i => shell (c.u i) (c.z i)) (c.level i₀) c.shell_size
  filter_upwards [hA (i₀+c.top) z₀ g.minimum le_rfl,h₁,h₂,hq c hp i₀] with y hr hu hm hy
  obtain ⟨tr⟩ := Chart.install h hd hs hz hr hu
  exact Chart.finance (a₀ := a y) (x₀ := x y) (hν := hν) (τ := τ) (K := K y)
    h hp tr hy hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
