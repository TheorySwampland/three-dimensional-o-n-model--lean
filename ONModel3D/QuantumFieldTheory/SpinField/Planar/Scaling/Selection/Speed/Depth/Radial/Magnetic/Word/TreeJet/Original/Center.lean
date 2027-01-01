module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Wall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Center an inner test against the actual shell marginal. The
conditioning identity uses only the finite cylinder probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

open Critical MeasureTheory NonGaussian Stress.Fixed
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (reader)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Report (Reads Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    (Y : Kernel (↥S → A) I) (P : Sensor A 0 L)

open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width center region)
open Recovery.Layer.Band.Tree (combine extent iterate)
open Recovery.Layer.Band (domain)
open Meet.Terminal (rule)
open StatisticalMechanics (shift)
open Layout (bias cell depth origin reach hub)
variable [MeasurableSpace A] [MeasurableSingletonClass A] {K : Channel (width m) A}
    {u p y : Site} {t H d j r : ℕ}

namespace Entry

variable (hc : Meet.Mixing.Interior K) (hr : Repeated L P.read)
    (q : support K (Layout.report m j d p) ⊆ S) (y : Site)
    {V : Kernel (↥S → A) J}
    (hv : V.Uses ↑(Layout.inner m j d p))
local notation "Q" => Recovery.Layer.Band.Tree.output (iterate (rule hc) P (Layout.depth m j d))
local notation "E₀" => Survey.position (Layout.origin m j d p) (Layout.reach m j d)
local notation "U" => sample K (Layout.report m j d p) q
local notation "o" => Layout.bias m j d L p y
local notation "O" => Output A (Layout.report m j d p)

include hc in
omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem report_uses :
    (U).Uses (Layout.inner m j d p : Set Site)ᶜ := by
  intro a b he
  have hq : Meet.Reading.project q a = Meet.Reading.project q b := by
    funext x
    exact he _ (Layout.inputs_sides hc (m := m) (j := j) (d := d) (p := p) x.property).2
  exact congrArg (fun z => (Meet.Erase.rows K (Layout.report m j d p).2
    (Layout.report m j d p).1 z).mass) hq

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem radius_pos (h : Layout.Room m j d) (ha : Layout.Aligned L d r p y) : 0 < r := by
  have hd := h.minimum
  have hl := Block.width_pos L
  have he := ha.wall
  have hw := Nat.le_mul_of_pos_left d hl
  omega

include hc hr hv in
theorem centered (hν : IsFreeBoundaryState betaChi ν) (f : O → J → ℝ) (i : O) :
    (∫ σ, Transfer.residual E₀ Q o
      (fun z => V.value P (f z) ∘ StatisticalMechanics.shift (-y)) i σ ∂ν.toMeasure) =
    Meet.Mixing.mean ((reader P).draw ν) S
      (fun x => (U).prob x i * ∑ l, V.prob x l * f i l) := by
  have he := Kernel.obs_join P (report_uses hc q) hv disjoint_compl_left i
  let g := fun a : O × J => if a.1 = i then f i a.2 else 0
  have eq : Transfer.residual E₀ Q o
      (fun z => V.value P (f z) ∘ StatisticalMechanics.shift (-y)) i =
      ((U).join V).value P g ∘ StatisticalMechanics.shift (-y) := by
    funext σ
    change Transfer.placed E₀ Q o i σ * (V.value P (f i) ∘ StatisticalMechanics.shift (-y)) σ = _
    rw [← report_placed P hc hr q y i]
    simp only [Function.comp_apply,Kernel.value,Fintype.sum_prod_type_right,g,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,ite_true]
    simp only [he,mul_sum,mul_assoc]
  rw [eq]
  change (∫ σ, ((U).join V).value P g (StatisticalMechanics.shift (-y) σ) ∂ν.toMeasure) = _
  rw [Kernel.value_shift _ _ hν]
  congr 1
  funext x
  simp only [Kernel.join,g,Fintype.sum_prod_type_right,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true,mul_assoc,mul_sum]

end Entry

namespace Entry

variable (hc : Meet.Mixing.Interior K) (hr : Repeated L P.read)
    (q : support K (Layout.report m j d p) ⊆ S)
    {V : Kernel (↥S → A) J}
    (hv : V.Uses ↑(Layout.inner m j d p))

include hr hv in
theorem interior (hν : IsFreeBoundaryState betaChi ν) (h : Layout.Room m j d)
    (ha : Layout.Aligned L d r p y)
    (f : Output A (Layout.report m j d p) → J → ℝ) (hf : ∀ i l, |f i l| ≤ 2)
    (hz : ∀ i, Meet.Mixing.mean ((reader P).draw ν) S
      (fun x => (sample K _ q).prob x i * ∑ l, V.prob x l * f i l) = 0) :
    Transfer.Interior (Survey.position (Layout.origin m j d p) (Layout.reach m j d)) ν
      (iterate (rule hc) P (Layout.depth m j d)).output (Layout.bias m j d L p y)
      (fun i => V.value P (f i) ∘ StatisticalMechanics.shift (-y)) r :=
  ⟨radius_pos y h ha,h.support ha,fun i => hv.near P y (f i),
    fun i => (V.value_test P (hf i)).comp (StatisticalMechanics.continuous_shift _).measurable,
    fun i => (centered P hc hr q y hv hν f i).trans (hz i)⟩

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
