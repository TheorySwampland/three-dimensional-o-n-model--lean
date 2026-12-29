module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Word.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Switch.Join

/-! # Growing periodic sections and their matrix readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram CenterPlane
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open Recovery.Plane.Sheet.Mirror
open Recovery.Plane.Sheet.Mirror.Time (translate Bounded)
open NonGaussian (betaChi)
open scoped Topology ComplexInnerProductSpace


open UniqueCFT.Entropy
open Equator.Plane (place)
open Angular (sectionAt matrixPeriod)
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The transverse torus grows before the number of retained digits.
Its spatial origin may vary to put the marks inside one initial cell. -/
structure Period where
  b : ℕ → ℕ+
  d : ℕ → ℕ+
  a : ∀ i, Flat.Section (b i) (d i)
  hb : Tendsto (fun i => (b i).val) atTop atTop
  hd : Tendsto (fun i => (d i).val) atTop atTop

abbrev limits : Filter (ℕ × ℕ) := atTop.curry atTop

namespace Period

variable (P : Period)

abbrev Op (v : ℕ × ℕ) :=
  Matrix (Flat.Layer v.2 (P.b v.1) (P.d v.1)) (Flat.Layer v.2 (P.b v.1) (P.d v.1)) ℂ

abbrev K (v : ℕ × ℕ) : P.Op v := Flat.layer v.2 (P.b v.1) (P.d v.1)

abbrev box (q : ℕ → ℕ+) (i : ℕ) := Cylinder.High.box (q i) (P.b i) (P.d i)

private theorem separate {b : ℕ → ℕ+} (hb : Tendsto (fun i => (b i).val) atTop atTop)
    (x y : ℤ) :
    ∀ᶠ i in atTop, (x : ZMod (b i).val) = y → x = y := by
  filter_upwards [hb.eventually (eventually_gt_atTop (y-x).natAbs)] with i hi he
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y (b i).val).mp he
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hi))).symm

theorem box_inj {q : ℕ → ℕ+} (hq : Tendsto (fun i => (q i).val) atTop atTop) (S : Finset Site) :
    ∀ᶠ i in atTop, Set.InjOn (P.box q i) (↑S) := by
  have h : ∀ᶠ i in atTop, ∀ x ∈ S, ∀ y ∈ S, P.box q i x = P.box q i y → x = y := by
    refine (eventually_all_finset S).mpr fun x _ => (eventually_all_finset S).mpr fun y _ => ?_
    filter_upwards [separate hq (x 0) (y 0),separate P.hb (x 1) (y 1),
      separate P.hd (x 2) (y 2)] with i h₀ h₁ h₂ he
    funext j
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact h₀ (congrArg Prod.fst he)
    · exact h₁ (congrArg (fun p => p.2.1) he)
    · exact h₂ (congrArg (fun p => p.2.2) he)
  exact h.mono fun _ hi x hx y hy => hi x hx y hy

theorem section_inj (S : Finset Sweep.Site) :
    ∀ᶠ i in atTop, Set.InjOn (sectionAt (P.a i)) (↑S) := by
  filter_upwards [P.box_inj (q := P.b) P.hb (S.image place)] with i hi x hx y hy he
  apply Equator.Plane.Bridge.place_inj
  apply hi (Finset.mem_image_of_mem place hx) (Finset.mem_image_of_mem place hy)
  exact Prod.ext rfl (add_right_cancel he)

variable {s t : Finset Bit}

def Fits (v : ℕ × ℕ) (s : Finset Bit) : Prop :=
  (∀ j ∈ s, j.2 < v.2) ∧
    Set.InjOn (sectionAt (P.a v.1)) (↑(Angular.edgeNeighbourhood (s.image Prod.fst)))

theorem fits (s : Finset Bit) : ∀ᶠ v in limits, P.Fits v s := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [P.section_inj (Angular.edgeNeighbourhood (s.image Prod.fst))] with i hi
  have hn : ∀ᶠ n : ℕ in atTop, ∀ j ∈ s, j.2 < n :=
    (eventually_all_finset s).mpr fun j _ => eventually_gt_atTop _
  exact hn.mono fun _ h => ⟨h,hi⟩

/-- Every fixed reading is represented in all sufficiently large boxes. -/
def present (v : ℕ × ℕ) (M : Matrix (Row s) (Row s) ℂ) : P.Op v :=
  if h : ∀ j ∈ s, j.2 < v.2 then matrixPeriod (sectionAt (P.a v.1)) h M else 0

theorem present_eq (v : ℕ × ℕ) (h : ∀ j ∈ s, j.2 < v.2) (M : Matrix (Row s) (Row s) ℂ) :
    P.present v M = matrixPeriod (sectionAt (P.a v.1)) h M := by
  unfold present
  rw [dite_eq_left h]

theorem present_star (M : Matrix (Row s) (Row s) ℂ) :
    ∀ᶠ v in limits, P.present v (Mᴴ) = (P.present v M)ᴴ := by
  filter_upwards [P.fits s] with v hv
  rw [P.present_eq v hv.1,P.present_eq v hv.1]
  exact Angular.matrixPeriod_star _ _ (hv.2.mono (Angular.subset_edgeNeighbourhood _)) M

theorem present_mul (M N : Matrix (Row s) (Row s) ℂ) :
    ∀ᶠ v in limits, P.present v (M*N) = P.present v M * P.present v N := by
  filter_upwards [P.fits s] with v hv
  rw [P.present_eq v hv.1,P.present_eq v hv.1,P.present_eq v hv.1]
  exact Angular.matrixPeriod_mul _ _ (hv.2.mono (Angular.subset_edgeNeighbourhood _)) M N

theorem present_join (hd : Disjoint s t)
    (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ) :
    ∀ᶠ v in limits, P.present v (MatrixAction.join hd M N) = P.present v M * P.present v N := by
  filter_upwards [P.fits (s ∪ t),P.fits s,P.fits t] with v hv hs ht
  rw [P.present_eq v hv.1,P.present_eq v hs.1,P.present_eq v ht.1]
  exact Angular.matrixPeriod_join _ _ (hv.2.mono (Angular.subset_edgeNeighbourhood _)) hd M N

end Period

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word
end
