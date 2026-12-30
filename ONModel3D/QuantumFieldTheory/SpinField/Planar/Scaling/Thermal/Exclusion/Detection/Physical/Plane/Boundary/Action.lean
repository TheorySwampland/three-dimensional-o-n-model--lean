module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Pull

/-! Test a weakly null bounded multiplier between two physical
vectors. An exterior approximation of the first vector has a
physical adjoint action on the second vector. The finite-plane
identity then gives zero for the full matrix coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary

open Filter MeasureTheory StatisticalMechanics
open Detection.Positive (square)
open Detection.Positive.Cross (Frame Space)
open Detection.Positive.Cross.Plane (State embed)
open Detection.Positive.Disk (origin extension)
open Detection.Positive.Disk.Split (Outside)
open Selection.Threshold (Fiber)
open Wall (vacuum)
open ContinuousLinearMap (adjoint)
open scoped Topology InnerProductSpace

local notation "Spin" => SpinConfiguration 2

variable {ι : Type*} {P : Fiber} {l : Filter ι} {U : Ultrafilter ι}
    {n d : ι → ℕ} {C : Frame P l} {X Y W : ι → Space} {Z : ι → Spin → ℝ}
    {F : Spin → ℝ} {v : Space} {A : State →L[ℝ] State}

open Detection.Positive.Disk.Cone (Member)
open Detection.Mixing (pull Projection)
open Thermal.Dose.Transport.Physical.Sample (Strong)

/-- Exterior cyclicity with simultaneous adjoint realization. -/
def Reaches (C : Frame P l) (hd : ∀ i, 1 ≤ d i) : Prop :=
  ∀ x y : P.E, ∀ ε > (0:ℝ), ∃ (A : ι → State →L[ℝ] State) (u : ι → State),
    (∀ᶠ i in l, Outside (hd i) (A i) ∧
      dist (embed (A i origin)) (C.lift i x) ≤ ε ∧ C.lift i y = embed (u i)) ∧
      Member C (fun i => adjoint (A i) (u i))

variable {hd : ∀ i, 1 ≤ d i} {x y : P.E}

theorem Reaches.pullback (h : Reaches C hd) {κ : Type*} {g : κ → ι} {m : Filter κ}
    (hg : Tendsto g m l) :
    Reaches (d := d ∘ g) (pull C hg) (fun i => hd (g i)) := by
  intro x y ε he
  obtain ⟨A,u,ha,z,hz⟩ := h x y ε he
  exact ⟨A ∘ g,u ∘ g,hg.eventually ha,z,Tendsto.comp hz hg⟩

variable (h : Reaches C hd)
    (hm : ∀ i, Measurable (Z i)) (hb : ∀ i σ, |Z i σ| ≤ 1)
    (hs : ∀ᶠ i in l, DependsOn (Z i) (square (d i) : Set Site))
    (hw : ∀ i, ‖W i‖ ≤ 1 ∧ ⇑(W i) =ᵐ[vacuum] Z i) (hz : Projection C W 0)
include h hm hb hs hw hz

theorem Reaches.lift (x y : P.E) :
    Tendsto (fun i => form (Z i) (C.lift i x) (C.lift i y)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let B := ‖y‖ + 1
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨A,u,ha,z,hz'⟩ := h x y (ε/2/B) (by positivity)
  have ht := Detection.Positive.Disk.Cone.evaluate hz
    (.of_forall fun i => (hw i).1) hz'
  rw [inner_zero_left] at ht
  filter_upwards [hs,ha,(C.norm y).eventually_le_const (lt_add_one _),
    Metric.tendsto_nhds.mp ht _ (half_pos he)] with i hi hi' hn hu
  have h₁ : dist (form (Z i) (embed (A i origin)) (C.lift i y)) 0 < ε/2 := by
    rw [hi'.2.2,vacuum_form hi'.1 _ (hm i) (hb i) hi (hw i).2]
    exact hu
  refine (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt ?_ h₁).trans_eq (add_halves ε))
  rw [dist_comm]
  exact (form_bound (hm i) (hb i) _ _ _).trans
    ((mul_le_mul hi'.2.1 hn (norm_nonneg _) (by positivity)).trans_eq
      (div_mul_cancel₀ _ hB.ne'))

omit h hm hb hs hw hz in
theorem form_symm (F : Spin → ℝ) (v w : Space) : form F v w = form F w v := by
  unfold form
  exact integral_congr_ae (.of_forall fun σ => congrArg (· * F σ) (mul_comm _ _))

theorem Reaches.test (hx : Strong C X x) (hy : Strong C Y y) :
    Tendsto (fun i => form (Z i) (X i) (Y i)) l (𝓝 0) := by
  have ht := h.lift hm hb hs hw hz x y
  have h₁ := Tendsto.mul hx (C.norm y)
  have h₂ := Tendsto.mul hy hx.norm
  rw [zero_mul] at h₁ h₂
  have he := h₁.add h₂
  rw [zero_add] at he
  refine ht.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) he)
  refine (dist_triangle _ (form (Z i) (X i) (C.lift i y)) _).trans
    (add_le_add ?_ ?_)
  · rw [dist_comm]
    exact form_bound (hm i) (hb i) _ _ _
  rw [dist_comm,form_symm _ (X i) (Y i),form_symm _ (X i) (C.lift i y)]
  exact form_bound (hm i) (hb i) _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary
end
