module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Cylinder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe

/-! Kelvin inversion as an exact change of the punctured field record.
Only the joint laws of compact tests supported off the pole enter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Filter MeasureTheory Set QFTInfra.Foundation
open Planar.Recovery.Strong.Magnetic (Window info info_mono info_le record measurable_record)
open Planar.Recovery.Plane (space vacuum project planeSpace past future common halfSpace recordSpace)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped InnerProductSpace

open Selection.Letter.Packet.Field.Plane.Vertex
  (offPole upper_offPole lower_offPole inversion_upper inversion_lower kelvin_test_support)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open Stress.Geometry.Probe (component_compact component_support)
open Transformation.Vector (lift lift_inversion project_good project_lift)
open UniqueCFT.Kelvin (Good)

variable {Q : FieldLaw 2} {Δ : ℝ}

theorem kelvin_component (Δ : ℝ) (i : Fin (2 : ℕ+)) (f : RealTest) :
    lift (kelvin Δ) (componentTest i f) = componentTest i (kelvin Δ f) := by
  refine SchwartzMap.ext fun x => PiLp.ext fun j => ?_
  change Fin 2 at j
  have h := project_lift (kelvin Δ) (componentTest (N := 2) i f) j
  have he : kelvin Δ (projectTest (N := 2) j (componentTest i f)) =
      projectTest (N := 2) j (componentTest i (kelvin Δ f)) := by
    erw [project_component,project_component]
    split_ifs <;> simp
  exact DFunLike.congr_fun (h.trans he) x

def kelvinWindow (Δ : ℝ) (f : Window offPole) : Window offPole := by
  have h := lift_inversion (kelvin_acts Δ) f.property.1 (subset_compl_singleton_iff.mp f.property.2)
  exact ⟨lift (kelvin Δ) f.val,h.1,subset_compl_singleton_iff.mpr h.2.1⟩

theorem kelvinWindow_twice (Δ : ℝ) : Function.Involutive (kelvinWindow Δ) := by
  intro f
  refine Subtype.ext (SchwartzMap.ext fun x => PiLp.ext fun j => ?_)
  change Fin 2 at j
  have h₀ := subset_compl_singleton_iff.mp f.property.2
  have h := project_lift (kelvin Δ) (lift (kelvin Δ) f.val) j
  have he : kelvin Δ (projectTest (N := 2) j (lift (kelvin Δ) f.val)) = projectTest (N := 2) j f.val := by
    rw [project_lift]
    exact (kelvin_acts Δ).twice (project_good f.property.1 h₀ j)
  exact DFunLike.congr_fun (h.trans he) x

theorem kelvinWindow_law (hc : Stress.ConformalLaw Q Δ) (n : ℕ) (f : Fin n → Window offPole) :
    Stress.SameLaw Q (fun i => (f i).val) (fun i => (kelvinWindow Δ (f i)).val) := by
  have h₀ (i) := subset_compl_singleton_iff.mp (f i).property.2
  obtain ⟨g,hg,he⟩ := (hc n (fun i => (f i).val) (fun i => (f i).property.1)).2 h₀
  have eq : (fun i => (kelvinWindow Δ (f i)).val) = g := by
    funext i
    refine SchwartzMap.ext fun x => ?_
    obtain ⟨-,h0,h⟩ := lift_inversion (kelvin_acts Δ) (f i).property.1 (h₀ i)
    by_cases hx : x = 0
    · subst x
      exact (image_eq_zero_of_notMem_tsupport h0).trans (he i).1.symm
    exact (h x).trans ((he i).2 x hx).symm
  rwa [eq]

/-- The Kelvin action on the record and its real test coordinates. -/
def kelvinChange (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q) : Change Q offPole where
  test := kelvinWindow Δ
  twice := kelvinWindow_twice Δ
  law := kelvinWindow_law hc
  side U hU := by
    refine ⟨by rcases hU with rfl|rfl; exact upper_offPole; exact lower_offPole,fun f hf x hx => ?_⟩
    obtain ⟨y,hy,rfl⟩ := kelvin_test_support (Δ := Δ) f.property.1
      (subset_compl_singleton_iff.mp f.property.2) hx
    rcases hU with rfl | rfl
    · exact inversion_upper (hf hy)
    · exact inversion_lower (hf hy)
  shared := hm

variable (hc : Stress.ConformalLaw Q Δ) (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)

theorem kelvin_pairs {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest) (hf : ∀ i, Good (f i))
    (g : (Fin n → ℝ) → ℂ) (hg : Measurable g) :
    (kelvinChange hc hm).Pairs
      (fun ω => g (fun i => ω (componentTest (N := 2) (l i) (f i))))
      (fun ω => g (fun i => ω (componentTest (N := 2) (l i) (kelvin Δ (f i))))) := by
  let a : Fin n → Window offPole := fun i =>
    ⟨componentTest (N := 2) (l i) (f i),component_compact (l i) (hf i).1,
      fun _ hx => (hf i).nonzero (component_support _ _ hx)⟩
  refine ⟨fun r => g (fun i => r (a i)),hg.comp (Measurable.of_eval fun _ => measurable_pi_apply _),
    .rfl,.of_forall fun ω => congrArg g (funext fun i => congrArg ω ?_)⟩
  exact (kelvin_component Δ (l i) (f i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
