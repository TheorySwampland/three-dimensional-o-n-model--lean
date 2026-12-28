module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sharp

/-! In the two-leg case a supporting affine bound already controls
the full heat mass. Only the local averaging probe requires a
high-order derivative estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter MeasureTheory Set NonGaussian
open Reheat (profile)
open scoped Topology

private theorem affine (n : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    Probe n D (fun x => 1-x) ∧ reading (fun x => 1-x) = -1 := by
  have hu := uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)
  have he : deriv (fun x : ℝ => 1-x) = fun _ => -1 := by
    funext x
    exact ((hasDerivAt_id' x).const_sub 1).deriv
  refine ⟨⟨contDiffOn_const.sub contDiffOn_id,fun x hx => ?_⟩,?_⟩
  · rw [iteratedDerivWithin_eq_iteratedDeriv hu (by fun_prop) hx, iteratedDeriv_succ',
      he, iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero n), norm_zero]
    exact hD
  · exact ((hasDerivAt_id' (0:ℝ)).const_sub 1).hasDerivWithinAt.derivWithin
      (hu _ (left_mem_Icc.mpr zero_le_one))

namespace Marking

variable {ν : State} {t : ℝ} {ℓ : ℕ → ℕ} {P : FieldLaw 2}

/-- For each outer word specify its actual leg separation. The only
smoothness estimate here concerns the local average of the marked
reading, with the same order-independent power at each order. -/
def Dipoles (P : FieldLaw 2) (Y : ℝ → Set (Marking ν t ℓ)) (M : ℝ) : Prop :=
  ∀ j : ℕ, ∃ K > (0 : ℝ), ∀ᶠ S : ℝ in atTop, ∀ m ∈ Y S,
    ∃ r > (0:ℝ), (∀ x ∈ Icc (0:ℝ) 1, m.radial x = profile P ((1+x)*r) / profile P r) ∧
      ∃ W, Window volume W m.z K S ∧ (3*t*m.y)⁻¹ ≤ K ∧
        Probe j (K * S ^ M) (localProbe volume W (m.kernel 0))

theorem Dipoles.budget {Y : ℝ → Set (Marking ν t ℓ)} {M : ℝ}
    (hy : Dipoles P Y M) {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) t ℓ Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 ≤ t) (hg : Relative (profile P)) :
    Budget (fun s => value '' Y s) M := by
  obtain ⟨D,hD,hd⟩ := dipole_total hν hS hp h hT ht hg
  intro j
  obtain ⟨K,hK,hk⟩ := hy j
  let B := max K (D*K)
  have hB : 0 < B := hK.trans_le (le_max_left _ _)
  have hKB : K ≤ B := le_max_left _ _
  refine ⟨B,hB,?_⟩
  filter_upwards [hk,eventually_gt_atTop 0] with s hs hs' v hv
  obtain ⟨m,hm,rfl⟩ := hv
  obtain ⟨r,hr,hf,W,hw,he,hp'⟩ := hs m hm
  obtain ⟨hi,hI⟩ := hd m r hr hf
  have hpt := point_of_bonds ν m.length m.bond
  have hn : ∀ᵐ z, 0 ≤ m.kernel 0 z := m.full.mono fun _ hz => hpt.nonneg m.realization hz
  have hnn := integral_nonneg_of_ae hn
  have hc : ContinuousOn (m.kernel 0) m.U :=
    m.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h' => ⟨le_rfl,h'⟩)
  obtain ⟨ha,ha'⟩ := affine j (by positivity : 0 ≤ B * s ^ M)
  have hl : Probe j (B * s ^ M) (localProbe volume W (m.kernel 0)) :=
    ⟨hp'.smooth,fun x hx => (hp'.bound x hx).trans
      (mul_le_mul_of_nonneg_right hKB (by positivity))⟩
  refine ⟨_,_,_,⟨ha,hl,?_,hnn,?_,by simp [localProbe],?_⟩,?_⟩
  · intro x hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self _ hx.1
  · rw [ha',neg_neg,mul_one]
    rw [div_eq_mul_inv] at hI
    exact hI.trans ((mul_le_mul_of_nonneg_left he hD.le).trans (le_max_right _ _))
  · intro x hx
    exact (hw.mass hi hn x hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKB hnn) (by positivity))
  · exact (hw.point hi (hc.continuousAt (m.domain.mem_nhds m.inside))
      (hp'.smooth.differentiableOn (by simp) 0 (left_mem_Icc.mpr zero_le_one))).symm

end Marking

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
