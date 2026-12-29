module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Mixing.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Digit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith

/-! A label with small redraw error on the infinite law has a small
defect in every large box with sufficiently many digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)
open Scaling.Equator.Contact.Outer
open Entry (observe Head)
open Plane (Bit block layer data sample block_mono)
open Plane.Bridge (Config)
open NonGaussian (betaChi)

local notation "Pat" => UniqueCFT.Entropy.Pattern

/-- The label read from a finite word. -/
def label {I : Type} {S T D : Finset Bit} (hS : S ⊆ D) (hT : T ⊆ S)
    (g : Pat T × Pat (S \ T) → I) (w : Pat D) : I := g (frame hS hT w).1

theorem label_eq {I : Type} {S T D : Finset Bit} (hS : S ⊆ D) (hT : T ⊆ S)
    (g : Pat T × Pat (S \ T) → I) {w v : Pat D} (h : restrictBits hS w = restrictBits hS v) :
    label hS hT g w = label hS hT g v :=
  congrArg (fun u => g (Mutual.subsetSplit hT u)) h

/-- A product table on a retained patch controls the defect on the whole box. -/
theorem extended {I : Type} [DecidableEq I] (μ : ProbabilityMeasure (Bit → Bool))
    {S T L D Y : Finset Bit} (hT : T ⊆ S) (hS : S ⊆ L) (hb : L ⊆ D) (hY : Y ⊆ D)
    (hd : Disjoint S Y) (g : Pat T × Pat (S \ T) → I) (r c : Pat L → ℝ)
    (hr : ∀ w, 0 ≤ r w) (hc : ∀ w, 0 ≤ c w)
    (hr' : ∀ w v, restrictBits hS w = restrictBits hS v → r w = r v)
    (hc' : ∀ w v, label hS hT g w = label hS hT g v → rest T w = rest T v → c w = c v) :
    defect μ ((hT.trans hS).trans hb) hY (label (hS.trans hb) hT g) ≤
      4 * ∑ w : Pat D, |UniqueCFT.Entropy.weight μ w -
        (r (restrictBits hb w) * c (restrictBits hb w)) * extension μ T hb w| := by
  have hside {w v : Pat D} (he : rest Y w = rest Y v) :
      restrictBits (hS.trans hb) w = restrictBits (hS.trans hb) v :=
    Hole.Assembly.restrict_eq (hS.trans hb) hd.symm he
  have hst := stability μ ((hT.trans hS).trans hb) hY (hd.mono_left hT)
    (label (hS.trans hb) hT g) (fun w v he => label_eq (hS.trans hb) hT g (hside he))
    (fun w => r (restrictBits hb w)) (fun w => c (restrictBits hb w) * extension μ T hb w)
    (fun _ => hr _) (fun _ => mul_nonneg (hc _) (extension_nonneg μ T hb _))
    (fun w v he => hr' _ _ (hside he))
    (fun w v hf he => congrArg₂ (· * ·)
      (hc' _ _ hf (congrArg (restrictBits (Finset.sdiff_subset_sdiff hb (Finset.Subset.refl T))) he))
      (extension_eq μ (hT.trans hS) hb he))
  simpa only [mul_assoc] using hst

variable {A B : Finset Sweep.Site} {k : ℕ} {I : Type} [DecidableEq I]

theorem box {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν) (hAB : A ⊆ B)
    (f : Head A B k → I) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ hkm : k ≤ m,
      Entry.left ν.toMeasure (Entry.head A B m) (observe (block m (layer n) \ block m B))
        (Label.tag (Multiply.Digit.lift hkm f)) ≤ ε) :
    ∀ᶠ n : ℕ in atTop, B ⊆ layer n ∧ ∀ᶠ m : ℕ in atTop, ∀ (hkm : k ≤ m)
      (hB : block m B ⊆ block m (layer n))
      (Y : Finset Bit) (hY : Y ⊆ block m (layer n)), Disjoint (block m B) Y →
      defect (data (sample n)) ((block_mono le_rfl hAB).trans hB) hY
        (label hB (block_mono le_rfl hAB) (Multiply.Digit.lift hkm f)) ≤ 16 * ε := by
  obtain ⟨l,⟨⟨_,hn⟩,hl⟩,hBl⟩ :=
    ((transfer hν A hε).and h |>.and (Plane.Limit.eventually_layer B)).exists
  filter_upwards [hn] with n hn
  refine ⟨hBl.trans hn.1,?_⟩
  filter_upwards [hn.2,hl] with m htr hleft hkm hB Y hY hd
  have hT : block m A ⊆ block m B := block_mono le_rfl hAB
  have hS : block m B ⊆ block m (layer l) := block_mono le_rfl hBl
  have hb : block m (layer l) ⊆ block m (layer n) := block_mono le_rfl hn.1
  obtain ⟨r,c,hr,hc,hr',hc',hs⟩ := product_table ν hS hT (Multiply.Digit.lift hkm f)
  have ht := htr hb (fun b => r b * c b)
  have he : (∑ w : Pat (block m (layer l)),
      |UniqueCFT.Entropy.weight (data ν) w - r w * c w|) ≤ ε := hs.trans_le (hleft hkm)
  have hx := extended (data (sample n)) hT hS hb hY hd (Multiply.Digit.lift hkm f)
    r c hr hc hr' hc'
  refine hx.trans ?_
  linarith only [ht,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
