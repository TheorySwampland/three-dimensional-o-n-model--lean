module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All but countably many sufficiently narrow inversion-symmetric annuli carry the required exactness at the center, on both boundary disks, and throughout the belt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar

open Set Metric Filter
open Loop.Time
open Refined.Cell (Dilates InteriorExact ExteriorExact chartRadius envelope)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Swap (Narrow)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {c : ℂ} {R b i o u s s' α κ r₀ : ℝ}

local notation "P" => planeNet G.net
local notation "W" => placed (planeNet G.net) s
local notation "W'" => placed (planeNet G.net) s'

variable [TopologicalSpace.SeparableSpace H]

theorem exceptional (q : Lower.Source G τ V) (hd : Dilates G) (hb : 0 < b)
    (hm : (1001/1000)*b + dist c 0 < R) :
    {o ∈ Ioo b (1001/1000*b) | ¬Radius.Selected P 0 c R b (b^2/o) o}.Countable := by
  have he := (Radius.inside q hd 0 c R).union (Radius.inside q hd c c b)
  let D := {o ∈ Ioi b | b^2/o ∈ {i ∈ Ioo 0 (R-dist c 0) |
    ¬InteriorExact P (ball 0 R) (ball c i)} ∪ {i ∈ Ioo 0 (b-dist c c) |
    ¬InteriorExact P (ball c b) (ball c i)}}
  have hc : D.Countable :=
    (show MapsTo (fun o => b^2/o) D _ from fun _ h => h.2).countable_of_injOn
      ((Swap.anti hb).injOn.mono fun _ h => h.1) he
  have hx := (Radius.outside_disk q 0 c R).union
    ((Radius.outside_ring q hd 0 c R hb).union (Swap.annulus q hb c R))
  refine (hc.union hx).mono ?_
  rintro o ⟨⟨ho₁,ho₂⟩,h⟩
  by_contra ho
  apply h
  have hv : o ∉ D := fun h => ho (.inl h)
  have hh : o < R-dist c 0 := by linarith only [hm,ho₂]
  have hi := Swap.inner hb ho₁
  have hp := hb.trans ho₁
  have hI : 0 < b^2/o := by positivity
  refine ⟨hI,hi,ho₁,by linarith only [hh],?_,?_,?_,?_,?_⟩
  · exact by_contra fun h => hv ⟨ho₁,.inl ⟨⟨hI,hi.trans (ho₁.trans hh)⟩,h⟩⟩
  · exact by_contra fun h => ho (.inr (.inl ⟨⟨hp,hh⟩,h⟩))
  · exact by_contra fun h => hv ⟨ho₁,.inr ⟨⟨hI,by rwa [dist_self,sub_zero]⟩,h⟩⟩
  · exact by_contra fun h => ho (.inr (.inr (.inl ⟨⟨ho₁,hh⟩,h⟩)))
  exact by_contra fun h => ho (.inr (.inr (.inr ⟨⟨ho₁,hh⟩,h⟩)))

theorem sparse (q : Lower.Source G τ V) (hd : Dilates G)
    (ht : Target W κ c b) :
    {o ∈ Ioo b (1001/1000*b) | ¬Radius.Selected P 0 c (chartRadius κ) b (b^2/o) o}.Countable :=
  exceptional q hd ht.positive
    (by linarith only [ht.room,dist_nonneg (x := c) (y := 0),Cell.chart_large ht.ratio])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
