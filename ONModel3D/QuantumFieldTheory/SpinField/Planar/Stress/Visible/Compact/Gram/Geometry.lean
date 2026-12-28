module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Range

/-!
# A common radius for the two sides of a stress Gram pairing

All stress centers lie in a fixed compact set above the plane. The
enlarged cubes around those centers, their spectators and all reflected
copies have a uniform separation margin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Gram

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Shell.Visitor (labels points sites physical)
open Insertion.Radial (Index dir)
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal)
open Sphere (planeMirror level)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B ρ d t : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {A : Tensor} {L : Set (Point 2)}

def doubled (ρ : ℝ) (x : Point 2) (y : Config 2 m) : Config 2 ((m+1)+(m+1)) :=
  Fin.append (planeMirror ρ ∘ Fin.cons x y) (Fin.cons x y)

/-- The two plane words with a center, before expanding the stress. -/
def word (ρ : ℝ) (x : Point 2) (y : Config 2 m) (hy : Function.Injective y)
    (hy' : ∀ i, ρ/2 < y i 0) (hx : ρ/2 < x 0 ∧ ∀ i, x ≠ y i) : Sphere.PlaneWord ρ where
  length := m+1
  label _ := 0
  point := Fin.cons x y
  distinct := Fin.cons_injective_iff.mpr ⟨by rintro ⟨j,hj⟩; exact hx.2 j hj.symm, hy⟩
  above i := by
    cases i using Fin.cases with
    | zero => exact hx.1
    | succ i => exact hy' i

theorem continuous_doubled (ρ : ℝ) (y : Config 2 m) : Continuous fun x => doubled ρ x y := by
  have hc : Continuous (fun x : Point 2 => (Fin.cons x y : Config 2 (m+1))) :=
    continuous_id.finCons (A := fun _ : Fin (m+1) => Point 2) continuous_const
  have hm : Continuous (planeMirror ρ) := Mirror.frame_continuous.add continuous_const
  refine continuous_pi fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [doubled, Fin.append_left, Function.comp_apply]
    exact hm.comp ((continuous_apply _).comp hc)
  | right i =>
    simp only [doubled, Fin.append_right]
    exact (continuous_apply _).comp hc

def constant (m : ℕ) (d : ℝ) : Fin (m+1) → ℝ := fun _ => d

theorem common (hy : Function.Injective y) (hy' : ∀ i, ρ/2 < y i 0) (hL : IsCompact L)
    (hi : ∀ x ∈ L, ρ/2 < x 0 ∧ ∀ i, x ≠ y i) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ L, Visitor.Apart (doubled ρ x y)
      (Fin.append (constant m d) (constant m d)) := by
  have hc := hL.image (continuous_doubled ρ y)
  have hd : ∀ v ∈ (fun x => doubled ρ x y) '' L, Function.Injective v := by
    rintro _ ⟨x,hx,rfl⟩
    let u := word ρ x y hy hy' (hi x hx)
    exact Sphere.plane_distinct u u
  obtain ⟨_,r,_,hr,hb⟩ := Transfer.exists_enclosed hc hd
  have he (j : Fin ((m+1)+(m+1))) :
      Fin.append (constant m (r/40)) (constant m (r/40)) j = r/40 := by
    cases j using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right, constant]
  refine ⟨r/40, by positivity, fun x hx i j hij => ?_⟩
  simp only [he]
  exact lt_of_lt_of_le (by linarith : 10 * (r/40 + r/40) < r) ((hb _ ⟨x,hx,rfl⟩).2 i j hij)

def Ready (ρ t : ℝ) (x : Point 2) (y : Config 2 m) : Prop :=
  ∀ i : Index, Function.Injective (points t (x,y) i) ∧ ∀ j, ρ/2 < points t (x,y) i j 0

theorem expanded (hy : Function.Injective y) (hy' : ∀ i, ρ/2 < y i 0) (hL : IsCompact L)
    (hi : ∀ x ∈ L, ρ/2 < x 0 ∧ ∀ i, x ≠ y i) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ L, Ready ρ t x y := by
  let U := {p : Point 2 | ρ/2 < p 0 ∧ ∀ j, p ≠ y j}
  have ho : IsOpen U := by
    unfold U
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_iInter_of_finite fun j => isOpen_ne_fun continuous_id continuous_const)
  let D (t : ℝ) (i : Index) := (Real.sqrt 2 * t) • dir i
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ L, ∀ i, x + D t i ∈ U ∧ x - D t i ∈ U := by
    refine hL.eventually_forall_of_forall_eventually fun x hx => eventually_all.mpr fun i => ?_
    have hp : Tendsto (fun z : ℝ × Point 2 => D z.1 i) (𝓝 (0,x)) (𝓝 0) := by
      have hh : Continuous (fun z : ℝ × Point 2 => D z.1 i) := by unfold D; fun_prop
      simpa [D] using hh.tendsto (0,x)
    have hv : Tendsto Prod.snd (𝓝 ((0:ℝ),x)) (𝓝 x) := continuous_snd.tendsto _
    have h₁ := hv.add hp
    have h₂ := hv.sub hp
    rw [add_zero] at h₁
    rw [sub_zero] at h₂
    exact (h₁.eventually (ho.eventually_mem (hi x hx))).and
      (h₂.eventually (ho.eventually_mem (hi x hx)))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t he ht x hx i
  obtain ⟨hp,hm⟩ := he x hx i
  constructor
  · refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨?_,hy⟩⟩
    · rintro ⟨j,hj⟩
      cases j using Fin.cases with
      | zero =>
        have hv : D t i ≠ 0 := smul_ne_zero
          (mul_ne_zero (by positivity) (show 0 < t from ht).ne') (Insertion.Radial.dir_ne i)
        change x - D t i = x + D t i at hj
        rw [sub_eq_add_neg] at hj
        exact hv (neg_eq_self.mp (add_left_cancel hj))
      | succ j => exact hp.2 j hj.symm
    · rintro ⟨j,hj⟩
      exact hm.2 j hj.symm
  intro j
  cases j using Fin.cases with
  | zero => exact hp.1
  | succ j =>
    cases j using Fin.cases with
    | zero => exact hm.1
    | succ j => exact hy' j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Gram
end
