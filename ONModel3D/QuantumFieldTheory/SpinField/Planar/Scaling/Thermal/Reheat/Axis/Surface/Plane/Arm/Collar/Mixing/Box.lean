module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Mixing.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith

/-! A redraw estimate on the true thermal state controls the splitting
defect on every late finite table, at the given tail accuracy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)
open Scaling.Equator.Contact.Outer
open Equator.Contact.Outer.Entry (observe Head)
open Equator.Plane (Bit block layer data block_mono)
open Equator.Plane.Bridge (Config)
open StatisticalMechanics.PhaseDiagram

local notation "Pat" => UniqueCFT.Entropy.Pattern

export Recovery.Plane.Arm.Collar (label label_eq defect extended product_table)

variable {A B : Finset Sweep.Site} {k : ℕ} {I : Type} [DecidableEq I]

theorem box (β : Length.Band) (hAB : A ⊆ B)
    (f : Head A B k → I) {ε : ℝ} (hε : 0 < ε)
    (htail : Opening.Buffer.Tail β A (ε^2))
    (h : ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ hkm : k ≤ m,
      Equator.Contact.Outer.Entry.left (XY.freeState β).toMeasure (Equator.Contact.Outer.Entry.head A B m) (observe (block m (layer n) \ block m B))
        (Label.tag (Multiply.Digit.lift hkm f)) ≤ ε) :
    ∀ᶠ n : ℕ in atTop, B ⊆ layer n ∧ ∀ᶠ m : ℕ in atTop, ∀ (hkm : k ≤ m)
      (hB : block m B ⊆ block m (layer n))
      (Y : Finset Bit) (hY : Y ⊆ block m (layer n)), Disjoint (block m B) Y →
      defect (data (Surface.sample β n)) ((block_mono le_rfl hAB).trans hB) hY
        (label hB (block_mono le_rfl hAB) (Multiply.Digit.lift hkm f)) ≤ 16 * ε := by
  obtain ⟨l,⟨⟨_,hn⟩,hl⟩,hBl⟩ :=
    ((transfer β A hε htail).and h |>.and (Equator.Plane.Limit.eventually_layer B)).exists
  filter_upwards [hn] with n hn
  refine ⟨hBl.trans hn.1,?_⟩
  filter_upwards [hn.2,hl] with m htr hleft hkm hB Y hY hd
  have hT : block m A ⊆ block m B := block_mono le_rfl hAB
  have hS : block m B ⊆ block m (layer l) := block_mono le_rfl hBl
  have hb : block m (layer l) ⊆ block m (layer n) := block_mono le_rfl hn.1
  obtain ⟨r,c,hr,hc,hr',hc',hs⟩ := product_table (XY.freeState β) hS hT (Multiply.Digit.lift hkm f)
  have ht := htr hb (fun b => r b * c b)
  have he : (∑ w : Pat (block m (layer l)),
      |UniqueCFT.Entropy.weight (data (XY.freeState β)) w - r w * c w|) ≤ ε := hs.trans_le (hleft hkm)
  have hx := extended (data (Surface.sample β n)) hT hS hb hY hd (Multiply.Digit.lift hkm f)
    r c hr hc hr' hc'
  refine hx.trans ?_
  linarith only [ht,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
