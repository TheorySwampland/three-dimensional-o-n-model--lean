module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Dyad.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Diameter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The vacuum pairing of the outer legs is a function of their difference. Its two odd derivatives cancel exactly, before any limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Multiple.Expansion (outerState outerState_pair)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ray (jet)
open Pulse (shift_zero shift_smooth label)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {m i : Fin 2}
    {k : ℕ} {x y z : Config 2 2} {p : Point 2}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


open Stress.Shear (emptyWord)

def vac (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) := vector G Δ emptyWord

include hc

theorem exterior_vac (m : Fin 2) (hy : Outside y) :
    ⟪externalPair G Δ m y,vac G Δ⟫ = spin G 2 (label m 2) y := by
  rw [vac,vector_eq_state,real_inner_comm,externalPair,
    outerState_pair hc _ emptyWord.good _ hy.1 hy.2]
  have he : Fin.append emptyWord.label (label m 2) = label m 2 := by
    funext j
    fin_cases j <;> rfl
  have hf : Fin.append emptyWord.point y = y := by
    funext j
    fin_cases j <;> rfl
  erw [he,hf]

theorem antisymmetric (m : Fin 2) (hy : Outside y) :
    (fun p => (⟪externalPair G Δ m (Pulse.shift y 1 p),vac G Δ⟫:ℂ)) =ᶠ[𝓝 0]
      (fun p => (⟪externalPair G Δ m (Pulse.shift y 0 (-p)),vac G Δ⟫:ℂ)) := by
  have hn : Tendsto (fun p : Point 2 => -p) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun p : Point 2 => -p) := continuous_id.neg
    simpa only [neg_zero] using h.tendsto 0
  filter_upwards [(shift_near y 1).eventually hy.eventually,
    ((shift_near y 0).comp hn).eventually hy.eventually] with p h₁ h₂
  change Outside (Pulse.shift y 0 (-p)) at h₂
  rw [exterior_vac hc _ h₁,exterior_vac hc _ h₂]
  have he : Pulse.shift y 1 p = fun i => Pulse.shift y 0 (-p) i + p := by
    funext i
    fin_cases i <;> simp [Pulse.shift]
  rw [he,shift_spin hc _ h₂.1]

theorem vacuum_zero (m : Fin 2) (hy : Outside y) (hk : Odd k) :
    Ray.read (total k (externalPair G Δ m) y).1 (total k (externalPair G Δ m) y).2
      (vac G Δ) = 0 := by
  let f (p : Point 2) := (⟪externalPair G Δ m (Pulse.shift y 0 p),vac G Δ⟫:ℂ)
  let L := (-1:ℝ) • ContinuousLinearMap.id ℝ (Point 2)
  have hs : ContDiffAt ℝ ∞ f (L 0) := by
    rw [map_zero]
    exact Ray.smooth_inner ((outside_smooth hc m (show Outside (Pulse.shift y 0 0) by
      rwa [Pulse.shift_zero])).comp 0 (shift_smooth y 0).contDiffAt) _
  have ht := (Ray.scale_change (axis (d:=2) 0) (axis 1) (-1)).linear k (h := f) (x := 0) hs
  simp only [neg_one_smul,_root_.neg_apply,ContinuousLinearMap.id_apply,neg_zero,
    Complex.ofReal_neg,Complex.ofReal_one,hk.neg_one_pow,neg_one_mul] at ht
  rw [total_read k (outside_smooth hc m hy),Fin.sum_univ_two,
    (Ray.congr_jet _ _ _ (antisymmetric hc m hy)).eq_of_nhds]
  exact add_eq_zero_iff_eq_neg.mpr (by rw [ht,neg_neg])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad
end
