module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Frame

/-! Finite window preparation at energy three. The source windows
are fixed before the moving field is chosen. Their first two heat
readings determine the squared eigenvector residual on each row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport

open Filter Metric Set
open scoped Topology InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {F : X → Fiber} {p : X} {k : ℕ}
    {w : ∀ q : X, I → (F q).E}

def defect (P : Fiber) (y : P.E) : ℝ :=
  ‖P.heat y - Real.exp (-3) • y‖

theorem defect_sq (P : Fiber) (y : P.E) :
    defect P y ^ 2 = ⟪P.heat (P.heat y), y⟫_ℝ -
      2 * Real.exp (-3) * ⟪P.heat y, y⟫_ℝ +
      Real.exp (-3)^2 * ⟪y,y⟫_ℝ := by
  have ht : ⟪P.heat (P.heat y),y⟫_ℝ = ⟪P.heat y,P.heat y⟫_ℝ := P.symmetric (P.heat y) y
  rw [defect,norm_sub_sq_real,ht,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),real_inner_smul_right]
  ring

/-- A fixed pair of windows and two additional same-window heat
measurements use only scalar data. -/
structure Readings (F : X → Fiber) (w : ∀ q : X, I → (F q).E) (p : X) : Prop where
  gram : ∀ i j, ContinuousAt (fun q => ⟪w q i, w q j⟫_ℝ) p
  first : ∀ i, ContinuousAt (fun q => ⟪(F q).heat (w q i),w q i⟫_ℝ) p
  second : ∀ i, ContinuousAt (fun q => ⟪(F q).heat ((F q).heat (w q i)),w q i⟫_ℝ) p
  fixed : ∀ i, w p i ∈ (F p).invariant

theorem Readings.defect (h : Readings F w p) (i : I) :
    ContinuousAt (fun q => Transport.defect (F q) (w q i)) p := by
  have hc : ContinuousAt (fun q => Transport.defect (F q) (w q i) ^ 2) p := by
    simp_rw [defect_sq]
    exact ((h.second i).sub ((h.first i).const_mul _)).add ((h.gram i i).const_mul _)
  simpa only [Function.comp_def,Transport.defect,Real.sqrt_sq (norm_nonneg _)] using hc.sqrt

theorem Readings.distance (h : Readings F w p) (i j : I) :
    ContinuousAt (fun q => dist (w q i) (w q j)) p := by
  have hc : ContinuousAt (fun q => ‖w q i - w q j‖ ^ 2) p := by
    simp_rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq]
    exact ((h.gram i i).sub ((h.gram i j).const_mul 2)).add (h.gram j j)
  simpa only [Function.comp_def,dist_eq_norm,Real.sqrt_sq (norm_nonneg _)] using hc.sqrt

/-- Only the vectors in one orthonormal cubic table are tested.
One finite window list suffices at a given tolerance. -/
def Prepared (F : X → Fiber) (w : ∀ q : X, I → (F q).E) (p : X) (k : ℕ) : Prop :=
  ∀ ε > (0:ℝ), ∃ s : Finset I, ∀ᶠ q in 𝓝 p, ∀ x : Fin k → (F q).E,
    (∀ i, x i ∈ (F q).cubic) → Orthonormal ℝ x →
    ∀ i, ∃ a ∈ s, dist (w q a) (x i) ≤ ε ∧ defect (F q) (w q a) ≤ ε

/-- A uniform operator bound permits approximation in the physical
norm alone. The estimate need only hold at the moving laws. -/
def Covers (F : X → Fiber) (w : ∀ q : X, I → (F q).E) (p : X) (k : ℕ) : Prop :=
  ∀ ε > (0:ℝ), ∃ s : Finset I, ∀ᶠ q in 𝓝 p, ∀ x : Fin k → (F q).E,
    (∀ i, x i ∈ (F q).cubic) → Orthonormal ℝ x →
    ∀ i, ∃ a ∈ s, dist (w q a) (x i) ≤ ε

theorem defect_le {P : Fiber} {x : P.E} (hx : x ∈ level P.heat 3) (y : P.E) :
    defect P y ≤ (‖P.heat‖ + Real.exp (-3)) * dist y x := by
  have he : P.heat x = Real.exp (-3) • x := Module.End.mem_eigenspace_iff.mp hx
  have ht : P.heat y - Real.exp (-3) • y =
      P.heat (y-x) - Real.exp (-3) • (y-x) := by
    rw [map_sub,he,smul_sub]
    abel
  rw [defect,ht,dist_eq_norm,add_mul]
  refine (norm_sub_le ..).trans (add_le_add (P.heat.le_opNorm _) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem Covers.prepared (h : Covers F w p k) {B : ℝ}
    (hB : ∀ᶠ q in 𝓝 p, ‖(F q).heat‖ ≤ B) : Prepared F w p k := by
  intro ε hε
  let C := max 1 (B + Real.exp (-3))
  have hC := zero_lt_one.trans_le (show 1 ≤ C from le_max_left ..)
  obtain ⟨s,hs⟩ := h (ε / C) (div_pos hε hC)
  refine ⟨s,?_⟩
  filter_upwards [hs,hB] with q hq hb x hx ho i
  obtain ⟨a,ha,he⟩ := hq x hx ho i
  refine ⟨a,ha,he.trans (div_le_self hε.le (le_max_left ..)),?_⟩
  exact (defect_le (hx i).2 _).trans ((mul_le_mul_of_nonneg_right
    ((add_le_add_left hb _).trans (le_max_right ..)) dist_nonneg).trans
      ((le_div_iff₀' hC).mp he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport
end
