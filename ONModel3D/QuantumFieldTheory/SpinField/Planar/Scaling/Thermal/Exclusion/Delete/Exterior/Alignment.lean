module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Frame

/-! A signed disk is tested only against its own radial state on the
observed plane. Saturation and the two strong vacuum estimates then give
the joint limit of positive kernels of different widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Board radius size scale_limit read)
open Detection.Positive.Cross (Frame Space image vector vector_norm wave mixed fitted inner_move)
open Detection.Mixing (Resolution distance reflection)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ : P.Charge}
    {a s : ℝ} {x : Resolution P} {D : P.E →L[ℝ] P.E}
    {C : ℝ → Frame P l} {b : Board l N a} {F : b.Action}

/-- The frame depends on the physical distance to the plane, so a pair
of widths uses the same family of tests at each common distance. -/
structure PlaneTest (C : ℝ → Frame P l) (b : Board l N a) (F : b.Action)
    (x : Resolution P) (D : P.E →L[ℝ] P.E) : Prop where
  isometry : ∀ᶠ i in l, Isometry (image (b.rep i))
  weak : ∀ k : ℕ, ∀ u : ι → ℕ,
    Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 ((2:ℝ)^(k+3) * a)) →
    Tendsto (fun i => ⟪vector b F i (u i),
      (C ((2:ℝ)^(k+3)*a)).lift i (D (x.state (k+3)))⟫_ℝ) l (𝓝 (‖D (x.state (k+3))‖^2))

theorem PlaneTest.aligned {K : Board.Patch N a}
    {T : ∀ i, Detection.Positive.Square.Map (size a (N i))}
    (h : PlaneTest C b F x D) (hb : b.Fitted K T F) (hf : b.Resolves F x D)
    {u : ι → ℕ} (hp : ∀ᶠ i in l, 1 ≤ u i) (k : ℕ)
    (ht : Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 ((2:ℝ)^(k+3)*a))) :
    Tendsto (fun i => dist (wave (u i) (read _ (K i)))
      ((C ((2:ℝ)^(k+3)*a)).lift i (D (x.state (k+3))))) l (𝓝 0) := by
  have hv : Tendsto (fun i => ‖vector b F i (u i)‖) l (𝓝 ‖D (x.state (k+3))‖) :=
    (hf.2 k _ ht).congr fun _ => (vector_norm _ _).symm
  have hh := (fitted hb h.isometry hp).add ((C _).strong _ hv (h.weak k _ ht))
  rw [add_zero] at hh
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _) hh

theorem aligned_product {u v : ι → Space} {w z : P.E} {A : Frame P l}
    (hu : Tendsto (fun i => dist (u i) (A.lift i w)) l (𝓝 0))
    (hv : Tendsto (fun i => dist (v i) (A.lift i z)) l (𝓝 0)) :
    Tendsto (fun i => ⟪u i,v i⟫_ℝ) l (𝓝 ⟪w,z⟫_ℝ) := by
  have h := inner_move (A.product z w) hv (A.norm w)
  have h' : Tendsto (fun i => ⟪A.lift i w,v i⟫_ℝ) l (𝓝 ⟪w,z⟫_ℝ) := by
    rw [real_inner_comm]
    exact h.congr fun _ => real_inner_comm _ _
  have hn : Tendsto (fun i => ‖v i‖) l (𝓝 ‖z‖) := by
    refine (A.norm z).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hv)
    rw [dist_comm,Real.dist_eq,dist_eq_norm]
    exact abs_norm_sub_norm_le ..
  exact inner_move h' hu hn

theorem aligned_neighbor {b : Board l N (a / 2)} {c : Board l N a}
    {F : b.Action} {G : c.Action} {K : Board.Patch N (a/2)} {J : Board.Patch N a}
    {T : ∀ i, Detection.Positive.Square.Map (size (a/2) (N i))}
    {U : ∀ i, Detection.Positive.Square.Map (size a (N i))}
    (hn : Tendsto N l atTop) (ha : 0 < a)
    (hd : 0 ≤ P.bottom χ) (hx : P.project χ (x.state 0) = x.state 0)
    (hs : 0 ≤ s) (hb : b.Fitted K T F) (hc : c.Fitted J U G)
    (hf : b.Resolves F x D) (hg : c.Resolves G x D)
    (hf' : PlaneTest C b F x D) (hg' : PlaneTest C c G x D) :
    Matches P χ l N (fun i => read _ ((K i).scaled hs))
      (fun i => read _ ((J i).scaled hs)) a ‖(Detection.Positive.rescale s x).state 0‖ := by
  refine scaled_neighbor hd hx hs hf.1 (fitted_neighbor hn ha hb hc hf hg ?_)
  intro k
  have hp := distance_pos hn ha k
  have h₁ := hf'.aligned hb hf hp (k+1) (half_scale hn ha k)
  have h₂ := hg'.aligned hc hg hp k (scale_limit hn ha k)
  rw [show k+1+3 = k+4 by omega,show (2:ℝ)^(k+4)*(a/2) = 2^(k+3)*a by
    rw [show k+4 = k+3+1 by omega,pow_succ]
    ring] at h₁
  refine (aligned_product h₁ h₂).congr' ?_
  filter_upwards [hp] with i hi
  exact (mixed hi (K i) (J i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
