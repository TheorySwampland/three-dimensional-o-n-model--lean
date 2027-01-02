module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Change
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The planar linear factor from the first stress descendant can be read on either displaced leg. Odd derivatives add the two readings with the same sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}

def project : Point 2 →L[ℝ] Point 2 :=
  ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 0).comp (ContinuousLinearMap.proj 0)) +
  ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 1).comp (ContinuousLinearMap.proj 1))

theorem project_apply (p : Point 2) : project p = p 0 • axis 0 + p 1 • axis 1 := by
  funext i
  simp [project,axis,Pi.single_apply]

theorem project_zero (p : Point 2) : project p 2 = 0 := by
  simp [project_apply,axis]

theorem plane_jet {F G : Point 2 → ℂ}
    (hF : ContDiffAt ℝ ∞ F 0) (hG : ContDiffAt ℝ ∞ G 0)
    (h : ∀ᶠ p in 𝓝 (0:Point 2), p 2 = 0 → F p = G p) (k : ℕ) :
    jet (axis 0) (axis 1) k F 0 = jet (axis 0) (axis 1) k G 0 := by
  have hm : Change project (axis 0) (axis 1) (axis 0) (axis 1) 1 := by
    intro L
    simp [project_apply,axis]
  have he : (fun p => F (project p)) =ᶠ[𝓝 0] fun p => G (project p) := by
    have ht : Tendsto project (𝓝 0) (𝓝 0) := by simpa using project.continuous.tendsto 0
    filter_upwards [ht.eventually h] with x hx
    exact hx (project_zero x)
  have hf := (congr_jet (axis 0) (axis 1) k he).eq_of_nhds
  rw [hm.linear k (h := F) (by rwa [map_zero]),hm.linear k (h := G) (by rwa [map_zero]),
    map_zero,one_pow,one_mul,one_mul] at hf
  exact hf

def first : Point 2 →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0)

def leaf (s : ℝ) (r : Point 2) (p : Point 2) := first p * radial s (r+p)

variable {s : ℝ} {r : Point 2}

theorem leaf_smooth (s : ℝ) (hr : r ≠ 0) : ContDiffAt ℝ ∞ (leaf s r) 0 := by
  have hs : ContDiffAt ℝ ∞ (radial s) (r+0) := by rw [add_zero];exact radial_smooth hr s
  exact first.contDiff.contDiffAt.mul (hs.comp 0 (contDiffAt_const.add contDiffAt_id))

theorem leaf_ne (hs : 0 < s) (ht : s < 2) (hr : r ≠ 0) (hp : coordinate r ≠ 0)
    (hk : 0 < k) : jet (axis 0) (axis 1) k (leaf s r) 0 ≠ 0 := by
  cases k with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | succ k =>
    have h : Change (ContinuousLinearMap.id ℝ (Point 2)) (axis 0) (axis 1)
        (axis 0) (axis 1) 1 := fun L => (one_mul _).symm
    have hv : ContDiffAt ℝ ∞ (radial s) (r + ContinuousLinearMap.id ℝ (Point 2) 0) := by
      rw [map_zero,add_zero]; exact radial_smooth hr s
    have hu : ContDiffAt ℝ ∞ (fun p => radial s (r+p)) 0 :=
      hv.comp (f := fun p => r + p) (g := radial s) 0 (contDiffAt_const.add contDiffAt_id)
    have he := h.jet_eq k (h := radial s) (p := r) (x := 0) hv
    simp only [ContinuousLinearMap.id_apply,one_pow,one_mul,add_zero] at he
    change jet _ _ _ (fun p => first p * radial s (r+p)) 0 ≠ 0
    rw [jet_linear _ _ first k hu,map_zero,zero_mul,add_zero,he]
    have hh : first (axis 0) + I * first (axis 1) = 1 := by simp [first,axis]
    rw [hh,mul_one]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) (radial_nonzero hs ht k hr hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
