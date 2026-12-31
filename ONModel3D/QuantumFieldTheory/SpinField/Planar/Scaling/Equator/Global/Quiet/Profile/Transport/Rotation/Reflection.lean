module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Rotation.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A scalar odd in one lattice coordinate has zero central
magnetic coefficient. Each angular generator changes sign
under a reflection that fixes the central spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open QFTInfra.Foundation (Point)
open Insertion (Frame Entries Rate Edge SensorWall)
open Rigid.Special.WallFilter
open Rigid.Special.WallFilter.Lattice (pair)
open Rigid.Special.Source.Flux (position_cubic clip_cubic sites_add)
open Mesh.Grid.Cube (sites direction_unit)
open Selection.Observation.Estimate.Single (spin gain)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Real (exp)

variable {F : Frame} {ν : State} {u P K H L α C : ℝ} {U : Raw}
    {i j : Fin 3} {X : Observable}

open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

theorem moment_reflect (hp : Polar F.defect) (a : Fin 3 → Bool)
    (σ : SpinConfiguration 2) (u : ℝ) (i j : Fin 3) :
    moment F u i j (σ ∘ sites 1 a) =
      (Stress.direction (a i) : ℝ) * (Stress.direction (a j) : ℝ) * moment F u i j σ := by
  have he := OrderedPhase.Wall.signedPermutation_stable (1 : Equiv.Perm (Fin 3)) _
    (direction_unit a) (F.extent u)
  simp only [moment,pair,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_bij' (fun z _ => sites 1 a z) (fun z _ => (sites 1 a).symm z)
    (fun z hz => signedPermutation_mem_box 1 a hz) ?_
    (fun z _ => (sites 1 a).symm_apply_apply z) (fun z _ => (sites 1 a).apply_symm_apply z) ?_
  · intro z hz
    apply (he _).mp
    change sites 1 a ((sites 1 a).symm z) ∈ box (F.extent u)
    rwa [(sites 1 a).apply_symm_apply]
  intro z _
  have hm : moveSpin z (σ ∘ sites 1 a) = moveSpin (sites 1 a z) σ ∘ sites 1 a :=
    funext fun w => congrArg σ (sites_add 1 a z w)
  have hv : F.defect j (moveSpin (sites 1 a z) σ ∘ sites 1 a) =
      (Stress.direction (a j) : ℝ) * F.defect j (moveSpin (sites 1 a z) σ) :=
    hp.cubic _ 1 a j
  simp only [shift,Function.comp_apply,hm,hv,position_cubic,clip_cubic,Equiv.Perm.one_apply]
  cases a i <;> cases a j <;> simp [Stress.direction]

theorem rotation_odd (hp : Polar F.defect) (u : ℝ) (i j : Fin 3) :
    ∃ a : Fin 3 → Bool, ∀ σ, rotation F u i j (σ ∘ sites 1 a) = -rotation F u i j σ := by
  by_cases he : i = j
  · subst j
    exact ⟨fun _ => true,fun _ => by simp [rotation]⟩
  let a := fun k => if k = i then false else true
  refine ⟨a,fun σ => ?_⟩
  simp only [rotation,Pi.sub_apply,moment_reflect hp]
  simp only [a,ite_eq_left rfl,ite_eq_right (Ne.symm he),show Stress.direction true = 1 by rfl,
    show Stress.direction false = -1 by rfl,Int.cast_one,Int.cast_neg]
  ring

theorem central_zero (A : Count.Axis ν α C) (hX : IsScalarProbe X)
    {a : Fin 3 → Bool} (ho : ∀ σ, X (σ ∘ sites 1 a) = -X σ) :
    Count.beta ν X = 0 := by
  let b := Count.beta ν X
  have hh := A.hasCount hX
  have hz : sites 1 a 0 = 0 := by
    funext i
    change Stress.direction (a i) * (0:ℤ) = 0
    rw [mul_zero]
  have he (R : ℕ) :
      prediction (Count.mark X 0 - (-b) • spin 0) R =
      prediction (Count.mark X 0 - b • spin 0) R := by
    let Y := Count.mark X 0 - b • spin 0
    have ht : Count.mark X 0 - (-b) • spin 0 =
        (-1:ℝ) • (fun σ => Y (σ ∘ sites 1 a) : Observable) := by
      funext σ
      simp only [Y,Count.mark,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
        spin,Function.comp_apply,hz,ho]
      ring
    rw [ht,prediction_smul,abs_neg,abs_one,one_mul]
    exact prediction_signedPermutation Y R 1 a
  have hx : Count.HasCount ν (Count.mark X 0) (-b) :=
    ⟨hh.bounded,hh.limit.congr fun R => congrArg (· / leg ν R) (he R).symm⟩
  have hb : b = -b := hh.unique hx A.free
  change b = 0
  linarith

theorem rotation_local (E : Count.Estimate F.ν)
    (h : Edge H) (hH : 0 < H) (hu : 0 < u) (hR : 128 ≤ u*exp F.t)
    (ht : Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A))
    (hp : Polar F.defect) (hV : F.V = vector (spacing F.t) U)
    (hs : ∀ σ, (U σ).IsSymm) (i j : Fin 3) :
    Count.Local F.ν E.α (4096*Count.inner (exp F.t) u) (rotation F u i j)
      (9*(E.B*(Count.volumeCost*(H*66)*P))) ∧ Count.beta F.ν (rotation F u i j) = 0 := by
  have hr := F.local_traction E h hH hu hR ht (by norm_num : (0:ℝ) ≤ 66)
    (angular_bound F hu i j)
  change Count.Local _ _ _ (surface F u U (angular F i j)) _ at hr
  rw [rotation_balance hu hV hs] at hr
  obtain ⟨_,ha⟩ := rotation_odd hp u i j
  exact ⟨hr,central_zero E.test hr.scalar ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
