module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Mask

/-! The near-center exclusion and the magnetic pair exclusion can shrink
on different schedules. One first fixes the radius around the stress,
then sends the width of the magnetic diagonal neighborhoods to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

/-- Delete a neighborhood of the stress center on every magnetic leg. -/
def centerMask (n j : ℕ) (v : Config 2 (n+1)) : ℝ :=
  ∏ i : Fin n, radialCut j (v 0 - v i.succ)

/-- At fixed center radius, delete pairwise close magnetic centers. -/
def jointMask (n j r : ℕ) (v : Config 2 (n+1)) : ℝ :=
  centerMask n j v * pairMask n r (Fin.tail v)

/-- The part removed by the second operation. -/
def magneticBand (n j r : ℕ) (v : Config 2 (n+1)) : ℝ :=
  centerMask n j v * (1 - pairMask n r (Fin.tail v))

theorem centerMask_cons (n j : ℕ) (x : Point 2) (y : Config 2 n) :
    centerMask n j (Fin.cons x y) = ∏ i, radialCut j (x - y i) := by
  simp only [centerMask, Fin.cons_zero, Fin.cons_succ]

theorem jointMask_cons (n j r : ℕ) (x : Point 2) (y : Config 2 n) :
    jointMask n j r (Fin.cons x y) = (∏ i, radialCut j (x - y i)) * pairMask n r y := by
  rw [jointMask, centerMask_cons, Fin.tail_cons]

theorem magneticBand_cons (n j r : ℕ) (x : Point 2) (y : Config 2 n) :
    magneticBand n j r (Fin.cons x y) =
      (∏ i, radialCut j (x - y i)) * (1 - pairMask n r y) := by
  rw [magneticBand, centerMask_cons, Fin.tail_cons]

theorem magneticBand_eq_sub (n j r : ℕ) :
    magneticBand n j r = fun v => centerMask n j v - jointMask n j r v := by
  funext v
  rw [magneticBand, jointMask, mul_sub, mul_one]

theorem centerMask_mem_Icc (n j : ℕ) (v : Config 2 (n+1)) :
    centerMask n j v ∈ Set.Icc (0 : ℝ) 1 := by
  have hp (i : Fin n) : 0 ≤ radialCut j (v 0 - v i.succ) := Real.smoothTransition.nonneg _
  refine ⟨Finset.prod_nonneg fun i _ => hp i, ?_⟩
  exact (Finset.prod_le_prod₀ (fun i _ => hp i)
    (fun _ _ => Real.smoothTransition.le_one _)).trans_eq Finset.prod_const_one

theorem jointMask_mem_Icc (n j r : ℕ) (v : Config 2 (n+1)) :
    jointMask n j r v ∈ Set.Icc (0 : ℝ) 1 := by
  have hc := centerMask_mem_Icc n j v
  have hp := pairMask_mem_Icc n r (Fin.tail v)
  exact ⟨mul_nonneg hc.1 hp.1, (mul_le_of_le_one_right hc.1 hp.2).trans hc.2⟩

theorem magneticBand_mem_Icc (n j r : ℕ) (v : Config 2 (n+1)) :
    magneticBand n j r v ∈ Set.Icc (0 : ℝ) 1 := by
  have hc := centerMask_mem_Icc n j v
  have hp := pairMask_mem_Icc n r (Fin.tail v)
  exact ⟨mul_nonneg hc.1 (sub_nonneg.mpr hp.2),
    (mul_le_of_le_one_right hc.1 (sub_le_self _ hp.1)).trans hc.2⟩

theorem centerMask_smooth (n j : ℕ) : ContDiff ℝ ∞ (centerMask n j) :=
  contDiff_prod fun i _ =>
    (radialCut_smooth j).comp ((contDiff_apply ℝ _ 0).sub (contDiff_apply ℝ _ i.succ))

theorem jointMask_smooth (n j r : ℕ) : ContDiff ℝ ∞ (jointMask n j r) := by
  have ht : ContDiff ℝ ∞ (fun v : Config 2 (n+1) => (Fin.tail v : Config 2 n)) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ _ i.succ
  exact (centerMask_smooth n j).mul ((pairMask_smooth n r).comp ht)

theorem jointMask_first (n j r : ℕ) (y : Config 2 n) :
    ContDiff ℝ ∞ (fun x : Point 2 => jointMask n j r (Fin.cons x y)) := by
  simp only [jointMask_cons]
  exact (contDiff_prod fun _ _ =>
    (radialCut_smooth j).comp (contDiff_id.sub contDiff_const)).mul contDiff_const

theorem radialCut_mono (v : Point 2) : Monotone (fun j => radialCut j v) := by
  intro j r hjr
  apply Real.smoothTransition.monotone
  refine sub_le_sub ?_ le_rfl
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hjr) _) (sq_nonneg _)

theorem centerMask_mono (n : ℕ) (v : Config 2 (n+1)) : Monotone (fun j => centerMask n j v) :=
  fun _ _ h => Finset.prod_le_prod₀ (fun _ _ => Real.smoothTransition.nonneg _)
    (fun _ _ => radialCut_mono _ h)

theorem pairMask_mono (n : ℕ) (v : Config 2 n) : Monotone (fun j => pairMask n j v) := by
  induction n with
  | zero => exact monotone_const
  | succ n ih =>
    intro j r h
    exact mul_le_mul (centerMask_mono n v h) (ih (Fin.tail v) h)
      (pairMask_mem_Icc n j _).1 (centerMask_mem_Icc n r _).1

theorem jointMask_cuts (n : ℕ) (r : ℕ → ℕ) : CutsCollision (fun j => jointMask n j (r j)) := by
  intro j
  refine ⟨(jointMask_smooth n j (r j)).continuous, ?_⟩
  intro v hv
  apply (collisionMask_cuts n (max j (r j))).2 v
  refine closure_mono ?_ hv
  intro u hu
  have hp : 0 < jointMask n j (r j) u :=
    (jointMask_mem_Icc n j (r j) u).1.lt_of_ne (Function.mem_support.mp hu).symm
  apply Function.mem_support.mpr
  rw [collisionMask, pairMask]
  exact (hp.trans_le (mul_le_mul
    (centerMask_mono n u (le_max_left j (r j)))
    (pairMask_mono n (Fin.tail u) (le_max_right j (r j)))
    (pairMask_mem_Icc n (r j) _).1 (centerMask_mem_Icc n _ u).1)).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
