module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Frame

/-! A bounded test against the exterior of a patch. The cut is specified
independently of the test. This keeps points on its boundary in the
actual partition when a test is enlarged or divided into pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

variable {S : Finset Sweep.Site → ℝ} {P Q X Y A B : Set ℂ}

def fee (S : Finset Sweep.Site → ℝ) (P X A : Set ℂ) : ℝ :=
  gain S X (P ∩ A) + gain S X (P \ A)

theorem inside (hp : Sweep.Window P) (ha : MeasurableSet A) :
    Sweep.Window (P ∩ A) :=
  ⟨hp.measurable.inter ha,hp.bounded.subset inter_subset_left⟩

theorem outside (hp : Sweep.Window P) (ha : MeasurableSet A) :
    Sweep.Window (P \ A) :=
  ⟨hp.measurable.diff ha,hp.bounded.subset sdiff_subset⟩

theorem fee_eq (S : Finset Sweep.Site → ℝ) (P X A : Set ℂ) :
    fee S P X A = Buffer.price S X ((P ∩ A) \ X) ((P \ A) \ X) := by
  rw [fee,gain_eq,gain_eq,Buffer.price]

theorem fee_flip (S : Finset Sweep.Site → ℝ) (P X A : Set ℂ) :
    fee S P X A = fee S P X Aᶜ := by
  rw [fee,fee,sdiff_eq,sdiff_eq,compl_compl,add_comm]

theorem fee_nonneg (he : ExteriorMonotone S) (hp : Sweep.Window P) (hx : Sweep.Window X)
    (ha : MeasurableSet A) : 0 ≤ fee S P X A := by
  rw [fee_eq]
  exact Buffer.nonneg he hx ((inside hp ha).sdiff hx) ((outside hp ha).sdiff hx)
    (by grind) (by grind)

theorem localize (hs : Submodular S) (he : ExteriorMonotone S)
    (hp : Sweep.Window P) (hq : Sweep.Window Q) (hx : Sweep.Window X)
    (hy : Sweep.Window Y) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hqp : Q ⊆ P) (hxy : X ⊆ Y) (hyq : Y ⊆ Q)
    (h : ∀ z ∈ Q, z ∉ Y → (z ∈ B ↔ z ∈ A)) :
    fee S P X A ≤ fee S Q Y B := by
  rw [fee_eq,fee_eq]
  refine Arm.Slot.Step.compare hs he hx hy ((inside hp ha).sdiff hx)
    ((outside hp ha).sdiff hx) ((inside hq hb).sdiff hy) ((outside hq hb).sdiff hy)
    (by grind) (by grind) (by grind) (by grind) (by grind) hxy ?_ ?_ ?_
  · intro z hz
    have hzp := hqp (hyq hz)
    grind
  · rintro z ⟨⟨hz,hb⟩,hn⟩
    exact ⟨⟨hqp hz,(h z hz hn).mp hb⟩,fun h' => hn (hxy h')⟩
  rintro z ⟨⟨hz,hb⟩,hn⟩
  exact ⟨⟨hqp hz,fun h' => hb ((h z hz hn).mpr h')⟩,fun h' => hn (hxy h')⟩

theorem divide (S : Finset Sweep.Site → ℝ)
    (hxp : X ⊆ P) (hyp : Y ⊆ P) (hd : Disjoint X Y) (A : Set ℂ) :
    fee S P (X ∪ Y) A = fee S P X (A \ Y) + fee S P Y (A ∪ X) := by
  rw [fee_eq,Arm.Slot.Step.append,fee_eq,fee_eq]
  congr 2 <;> grind

theorem local_charge (hs : Submodular S) (he : ExteriorMonotone S)
    (hp : Sweep.Window P) (hx : Sweep.Window X) (ha : MeasurableSet A)
    (hb : Sweep.Window B) (hy : Sweep.Window Y) (hd : Disjoint B X)
    (hxy : Disjoint X Y) (hpy : Disjoint P Y)
    (h : ∀ z ∈ P, z ∉ X → (z ∈ A ↔ z ∈ B)) :
    Arm.Slot.charge S X B Y ≤ fee S P X A := by
  rw [fee_eq]
  refine Buffer.upper hs he hx ((inside hp ha).sdiff hx)
    ((outside hp ha).sdiff hx) hb hy ?_ (by grind) ?_
  · rintro z ⟨⟨hz,ha⟩,hn⟩
    exact (h z hz hn).mp ha
  refine disjoint_left.mpr ?_
  rintro z (hb|hy) (hx|⟨⟨hz,ha⟩,hn⟩)
  · exact disjoint_left.mp hd hb hx
  · exact ha ((h z hz hn).mpr hb)
  · exact disjoint_left.mp hxy hx hy
  · exact disjoint_left.mp hpy hz hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
