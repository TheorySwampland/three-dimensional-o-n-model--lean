module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Read
import Mathlib.Tactic.Linarith

/-! Scaling a marked diagram scales its entire tree of magnetic fields.
At a conformal law the resulting reading stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Table

open QFTInfra.Foundation QFTInfra.CFT Filter MvPolynomial
open Critical.Interaction (Kernel)
open Diagram (Shape Data Drawing Branch Valid)
open Diagram.Normalize (data center_data size_data radius_point_sub)
open scoped Topology

variable {κ : Type} [Fintype κ] {s : Shape} {A B a R : ℝ} {x : Data s}
    {K : Kernel 2} {Δ : ℝ} {k : Kit κ}

theorem zoom_zoom (Δ : ℝ) (u v : Point 2) (ha : 0 < a) (hR : 0 < R) (T : Table) :
    zoom Δ u a (zoom Δ v R T) = zoom Δ (u + a • v) (a * R) T := by
  rw [zoom,zoom,zoom,push_push]
  have h : (fun x : Point 2 => u + a • x) ∘ (fun x => v + R • x) =
      fun x => u + a • v + (a*R) • x := by
    funext x
    rw [Function.comp_apply,smul_add,smul_smul,add_assoc]
  rw [h,Real.mul_rpow ha.le hR.le,mul_comm (a^Δ)]

theorem stretch_stretch (Δ : ℝ) (ha : 0 < a) (hR : 0 < R) (T : Table) :
    stretch Δ a (stretch Δ R T) = stretch Δ (a * R) T := by
  rw [← zoom_zero,← zoom_zero,zoom_zoom Δ _ _ ha hR,smul_zero,add_zero,zoom_zero]

theorem mark_stretch (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (c : Point 2) (ha : 0 < a) (hR : 0 < R)
    (T : Table) :
    mark K Δ k (a • c) (a*R) (stretch Δ a T) = stretch Δ a (mark K Δ k c R T) := by
  have he : (a*R)⁻¹ * a = R⁻¹ := by rw [mul_inv,mul_right_comm,inv_mul_cancel₀ ha.ne',one_mul]
  rw [mark,mark,← zoom_zero,zoom_zoom Δ _ _ (inv_pos.mpr (mul_pos ha hR)) ha,
    smul_zero,add_zero,smul_smul,he,zoom_zoom Δ _ _ ha hR,zero_add]

theorem run_stretch (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (hB : 0 < B) (c : Point 2) (ha : 0 < a)
    (hR : 0 < R) (n : ℕ) (T : Table) :
    run K Δ k B (a • c) (a*R) n (stretch Δ a T) = stretch Δ a (run K Δ k B c R n T) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih,mul_assoc,mark_stretch K Δ k c ha (mul_pos hR (pow_pos hB n))]

theorem kids_data (B : ℝ) (ha : 0 < a) (v : Point 2) (x : Data s) (q : Option (Branch s)) :
    kids B (data ha v x) q = kids B x q := by
  classical
  have h (i j : Branch s) : Below B (data ha v x) i j ↔ Below B x i j := by
    simp only [Below,center_data,size_data,radius_point_sub ha,mul_lt_mul_iff_right₀ ha]
  ext i
  cases q <;> simp only [kids,Finset.mem_filter,h]

theorem tree_stretch (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (hB : 0 < B) (ha : 0 < a)
    (x : Data s) (n : ℕ) (i : Branch s) :
    tree K Δ k B (data ha 0 x) n i = stretch Δ a (tree K Δ k B x n i) := by
  induction n generalizing i with
  | zero => rw [tree,tree,map_one]
  | succ n ih =>
    cases i with
    | inl i =>
      rw [tree,tree,map_smul,stretch,push_X,← smul_eq_C_mul,smul_smul]
      change (a * (x.1 i).2.1.val)^Δ • X ((x.1 i).2.2,a • ((x.1 i).1 - 0)) = _
      rw [sub_zero,Real.mul_rpow ha.le (x.1 i).2.1.property.le,mul_comm (a^Δ)]
    | inr i =>
      rw [tree,tree,kids_data]
      simp only [ih,← map_prod]
      change run K Δ k B (a • ((x.2 i).1 - 0)) (a * (x.2 i).2.val) _ _ = _
      rw [sub_zero,run_stretch K Δ k hB _ ha (x.2 i).2.property]

/-- The geometric and regularity conditions for reading a marked diagram. -/
structure Sound (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (A B : ℝ) : Prop where
  protect : 4096 ≤ A
  ratio : A^2 < B
  conformal : (Stress.magneticExtension K).IsConformal fun _ => Δ
  regular : ∀ n i x, Function.Injective x → ContinuousAt (K n i) x
  inside : ∀ i, k.inner i ∈ Clean (Ball 0 unit)
  outside : ∀ i, k.outer i ∈ Clean (Inner 0 1)

namespace Sound

variable (h : Sound K Δ k A B)
include h

omit [Fintype κ] in
theorem one_lt : 1 < A := by linarith only [h.protect]

omit [Fintype κ] in
theorem large : 1 ≤ B := by nlinarith only [h.one_lt,h.ratio]

omit [Fintype κ] in
theorem pos : 0 < B := zero_lt_one.trans_le h.large

theorem measurable (s : Shape) : Measurable fun x : Drawing A B s => diagram K Δ k B x.val := by
  refine Continuous.measurable (continuous_iff_continuousAt.mpr fun x => ?_)
  exact diagram_tendsto (K := fun _ => K) (Δ := fun _ => Δ) (k := fun _ => k) h.protect h.ratio
    (subset_closure x.property) continuous_subtypeVal.continuousAt tendsto_const_nhds
    ⟨fun _ _ => tendsto_const_nhds,fun _ => rfl,fun _ => rfl,h.inside,h.outside⟩
    (fun n i _ y₀ hy ht => (h.regular n i y₀ hy).tendsto.comp ht)
    (fun _ => symmetric h.conformal) (symmetric h.conformal)

theorem diagram_scale (ha : 0 < a) (hx : Valid A B x) :
    diagram K Δ k B (data ha 0 x) = diagram K Δ k B x := by
  have ht := fun i => tree_converges (l := (⊤ : Filter Unit)) (x := fun _ => x)
    (K := fun _ => K) (Δ := fun _ => Δ) (k := fun _ => k) h.protect h.ratio
    (subset_closure hx) tendsto_const_nhds (fun _ _ => rfl) (fun _ _ => rfl) tendsto_const_nhds
    ⟨fun _ _ => tendsto_const_nhds,fun _ => rfl,fun _ => rfl,h.inside,h.outside⟩
    (fun n i _ y₀ hy ht => (h.regular n i y₀ hy).tendsto.comp ht)
    (fun _ => symmetric h.conformal) (symmetric h.conformal) (Fintype.card (Branch s)) i
  have hm := Converges.prod (kids B x none) (fun i _ => ht i) fun _ hi _ hj hij =>
    kids_apart h.protect h.ratio (subset_closure hx) hi hj hij
  rw [diagram,diagram,kids_data]
  simp only [tree_stretch K Δ k h.pos,← map_prod]
  exact value_stretch h.conformal ha hm.clean

end Sound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Table
end
