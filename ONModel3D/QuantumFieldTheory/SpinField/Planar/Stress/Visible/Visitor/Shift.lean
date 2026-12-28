module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Local

/-!
# Translation of cutoffs, annuli and external positions
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

variable {m : ℕ} {p x v : Point 2} {r : ℝ} {y : Config 2 m} {g : RealTest}

def move (v : Point 2) (g : RealTest) : RealTest := g.compSubConstCLM ℝ v

def shift (v : Point 2) (y : Config 2 m) : Config 2 m := fun i => y i + v

def rim (g : RealTest) : Set (Point 2) := tsupport (fderiv ℝ g)

theorem move_apply (v : Point 2) (g : RealTest) (x : Point 2) :
    move v g x = g (x-v) := rfl

theorem move_zero (g : RealTest) : move 0 g = g := by
  ext x
  rw [move_apply, sub_zero]

theorem shift_zero (y : Config 2 m) : shift 0 y = y := by
  funext i
  simp [shift]

theorem shift_injective (hy : Function.Injective y) (v : Point 2) :
    Function.Injective (shift v y) :=
  fun _ _ h => hy (add_right_cancel h)

theorem shift_withCenter (hy : Function.Injective y)
    (h : ∀ i, y i + v ≠ 0) : Function.Injective (withCenter (shift v y)) :=
  Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => h i hi, shift_injective hy v⟩

theorem displacement (x p v : Point 2) : x + v - (p + v) = x - p := by abel

theorem move_partial (g : RealTest) (x v : Point 2) (i : Fin 3) :
    wardPartial ℝ i (move v g) (x + v) = wardPartial ℝ i g x := by
  simp only [wardPartial_apply]
  change fderiv ℝ (fun a => g (a-v)) (x+v) _ = _
  rw [fderiv_comp_sub,add_sub_cancel_right]

theorem Inside.move (hg : Inside g p r) (v : Point 2) :
    Inside (Visitor.move v g) (p+v) r := by
  intro a ha
  have hm : a - v ∈ tsupport ⇑g :=
    tsupport_comp_subset_preimage (f := fun z => z-v) g (by fun_prop) ha
  change radius (a - (p+v)) < r
  rw [show a - (p+v) = a-v-p by abel]
  exact hg hm

theorem Inside.compact (hg : Inside g p r) : HasCompactSupport ⇑g := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p r)
  intro a ha
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (Collision.norm_le_radius _).trans
    (show radius (a-p) < r from hg (subset_tsupport _ ha)).le

theorem rim_subset (g : RealTest) : rim g ⊆ tsupport ⇑g :=
  tsupport_fderiv_subset ℝ

theorem Inside.compact_rim (hg : Inside g p r) : IsCompact (rim g) :=
  hg.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) (rim_subset g)

theorem outside_rim {c : ℝ} (h : ∀ᶠ a in 𝓝 x, g a = c) : x ∉ rim g := by
  rw [rim, notMem_tsupport_iff_eventuallyEq]
  have he : (⇑g : Point 2 → ℝ) =ᶠ[𝓝 x] fun _ => c := h
  filter_upwards [he.eventuallyEq_nhds] with z hz
  rw [hz.fderiv_eq,fderiv_const_apply, Pi.zero_apply]

theorem move_one (h : ∀ᶠ a in 𝓝 x, g a = 1) (v : Point 2) :
    ∀ᶠ a in 𝓝 (x + v), move v g a = 1 := by
  have ht : Tendsto (fun a : Point 2 => a-v) (𝓝 (x+v)) (𝓝 x) := by
    simpa only [add_sub_cancel_right] using
      (show Continuous (fun a : Point 2 => a-v) by fun_prop).tendsto (x+v)
  exact ht.eventually h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
