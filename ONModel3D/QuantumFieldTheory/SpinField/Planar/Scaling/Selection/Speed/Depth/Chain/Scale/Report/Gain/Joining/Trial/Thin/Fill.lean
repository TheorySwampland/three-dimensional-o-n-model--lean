module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Definition

/-! Insert a smaller word into a fixed exterior and interchange the two fibers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin

open Finset Reference StatisticalMechanics
open Recovery.Letter (Word)
open Reflect (slice partialField windowField)
open Reflect.Trial (Admissible payment payment_mono)
open Meet.Reading (project fiber)
open scoped Classical

variable {A : Type} {R N r n m l : ℕ} {i : Site}

/-- Overwrite only the small box. -/
def plug (x : Word A R) (v : Word A N) : Word A N :=
  fun j => if hj : j.val ∈ box R then x ⟨j.val,hj⟩ else v j

theorem project_plug (h : box R ⊆ box N) (x : Word A R) (v : Word A N) :
    project h (plug x v) = x := by
  funext j
  exact dite_eq_left j.property

theorem plug_project (h : box R ⊆ box N) (v : Word A N) : plug (project h v) v = v := by
  funext j
  dsimp only [plug]
  split <;> rfl

theorem plug_twice (x y : Word A R) (v : Word A N) : plug x (plug y v) = plug x v := by
  funext j
  by_cases hj : j.val ∈ box R
  · simp only [plug,dite_eq_left hj]
  simp only [plug,dite_eq_right hj]

theorem plug_restore (h : box R ⊆ box N) (x z : Word A R) (v : Word A N)
    (hv : project h v = z) : plug z (plug x v) = v := by
  rw [plug_twice,← hv,plug_project h]

theorem plug_sum [Fintype A] (h : box R ⊆ box N) (x z : Word A R) (f : Word A N → ℝ) :
    ∑ v with project h v = z, f (plug x v) = ∑ u with project h u = x, f u := by
  refine sum_nbij' (plug x) (plug z) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun v _ => mem_filter.mpr ⟨mem_univ _,project_plug h x v⟩
  · exact fun u _ => mem_filter.mpr ⟨mem_univ _,project_plug h z u⟩
  · exact fun v hv => plug_restore h x z v (mem_filter.mp hv).2
  exact fun u hu => plug_restore h z x u (mem_filter.mp hu).2

variable [Nonempty A]

theorem plug_in (h : box R ⊆ box N) (x : Word A R) (v : Word A N) (hi : i ∈ box R) :
    Carrier.extend (plug x v) i = Carrier.extend x i := by
  simp only [Carrier.extend,dite_eq_left (h hi),plug,dite_eq_left hi]

theorem plug_out (x : Word A R) (v : Word A N) (hi : i ∉ box R) :
    Carrier.extend (plug x v) i = Carrier.extend v i := by
  by_cases hj : i ∈ box N
  · simp only [Carrier.extend,dite_eq_left hj,plug,dite_eq_right hi]
  simp only [Carrier.extend,dite_eq_right hj]

theorem plug_match (h : box R ⊆ box N) {x z : Word A R}
    (hx : ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j)
    {v : Word A N} (hv : project h v = z) :
    ∀ j ∉ box r, Carrier.extend (plug x v) j = Carrier.extend v j := by
  intro j hj
  by_cases hr : j ∈ box R
  · rw [plug_in h _ _ hr,hx j hj,← plug_in h z v hr,← hv,plug_project h]
  exact plug_out x v hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin
end
