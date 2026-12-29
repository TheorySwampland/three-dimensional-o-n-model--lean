module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Slant
public import UniqueCFT.Entropy.Loop.Anchor.Estimate

/-! # A common order for both horizontal increments

Using the normal coordinate first and the fixed lexicographic order
on ties makes the order invariant under translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real Metric
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

open TwoSided

variable {S : Finset Sweep.Site → ℝ} {M h : ℝ} {A B : Set ℂ}

def clock (a : Circle) := Anchor.byTime (normal a)
  (Complex.measurable_im.comp (rotation a).symm.continuous.measurable)

theorem clock_add (a : Circle) (w z d : ℂ) :
    (clock a).rank (w+d) < (clock a).rank (z+d) ↔
      (clock a).rank w < (clock a).rank z := by
  simp [clock,Anchor.byTime,Anchor.key_lt,normal_add]

def past (A : Set ℂ) (a : Circle) (h : ℝ) (z : ℂ) :=
  (clock a).history (front A h) A z

def fee (S : Finset Sweep.Site → ℝ) (A : Set ℂ) (a : Circle) (h : ℝ) (z : ℂ) :=
  pressure S (past A a h z) z

theorem past_window (hw : Sweep.Window A) (ho : IsOpen A) (a : Circle) (h : ℝ) (z : ℂ) :
    Sweep.Window (past A a h z) :=
  (clock a).window (front_window hw ho h) hw z

theorem early {a : Circle} {w z : ℂ} (hw : w ∈ extend A 0 h)
    (ht : (clock a).rank w < (clock a).rank z) : w ∈ past A a h z := by
  by_cases hA : w ∈ A
  · exact Or.inl hA
  exact Or.inr ⟨⟨hw,hA⟩,ht⟩

theorem fee_integrable (hs : StripEntropy S M) (hw : Sweep.Window A) (ho : IsOpen A)
    (a : Circle) (h : ℝ) : IntegrableOn (fee S A a h) (front A h) :=
  (clock a).integrable_history hs.site (front_window hw ho h) hw

theorem fee_integral (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hw : Sweep.Window A) (ho : IsOpen A) (a : Circle) (hh : 0 ≤ h) :
    (∫ z in front A h, fee S A a h z) = elongated S A h - elongated S A 0 := by
  have e := (clock a).integral hs.submod hs.translate hs.site he (front_window hw ho h)
    hw disjoint_sdiff_left
  have hu : front A h ∪ A = extend A 0 h := sdiff_union_of_subset (subset_extend le_rfl hh A)
  rw [hu] at e
  rw [elongated_zero]
  exact e

theorem fee_le (hs : StripEntropy S M) (hw : Sweep.Window A) (ho : IsOpen A)
    (hw' : Sweep.Window B) (ho' : IsOpen B) (a : Circle) (h : ℝ) {d : ℂ}
    (he : ∀ z ∈ A, z+d ∈ B) (z : ℂ) :
    fee S B a h (z+d) ≤ fee S A a h z := by
  let K := (fun w => w+d) ⁻¹' past B a h (z+d)
  have hk : MeasurableSet K :=
    (past_window hw' ho' a h (z+d)).measurable.preimage (measurable_id.add measurable_const)
  unfold fee
  rw [pressure_translate (A := K) S d (fun _ => Iff.rfl)]
  refine pressure_antitone hs.submod hs.site (past_window hw ho a h z).measurable hk ?_ _
  rintro w (ha | ⟨⟨⟨u,hu,hu'⟩,_⟩,ht⟩)
  · exact Or.inl (he _ ha)
  refine early ⟨u,hu,?_⟩ ((clock_add a w z d).mpr ht)
  rw [add_sub_right_comm]
  exact he _ hu'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
