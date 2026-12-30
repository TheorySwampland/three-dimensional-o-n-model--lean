module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Reading

/-! Physical words and their whole-plane sections. In particular the
vacuum matrix element before the scale limit is the integral of the
actual translated finite readings, at that row's own temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Recovery.Plane.Hole (Reading)
open Equator.Rigid.Special.Axis.Probe (measurable_value value_bound)
open Recovery.Plane (face face_le)
open Recovery.Plane.Sheet (mul mul_ae mul_norm mul_adjoint)
open Ultra

open CenterPlane
open Stiffness.Markov (lower upper)

local notation "pastInfo" => observed 2 (lower 0 0)
local notation "nextInfo" => observed 2 (upper 0 0)

open Equator.Rigid.Special.Axis
open Light.Plane (count)
open Lift (Steps Cut)

open Probe (Fits)
open Light.Plane (rectangle)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

def chain (t : ℕ → ℝ) (f : Cut → ℕ → Reading) : Steps → sections (family b)
  | [] => vacuum b
  | (s,k)::l => (k.c:ℂ) • act (wholePower b (count t s))
      (act (wholeCut b (f k)) (chain t f l))

theorem chain_apply (t : ℕ → ℝ) (f : Cut → ℕ → Reading) (l : Steps) (n : ℕ) :
    (chain b t f l).val n =
      (lpMeas ℂ ℂ face 2 (XY.freeState (b n)).toMeasure).orthogonalProjectionOnto
        (profile t f n (b n) l) := by
  induction l with
  | nil =>
    rw [chain,profile]
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (unitVector (b n))).symm
  | cons z l ih =>
    obtain ⟨s,k⟩ := z
    rw [chain,profile,map_smul]
    simp only [Submodule.coe_smul,Pi.smul_apply,act_apply,wholePower,wholeCut,ih]
    rw [cut_project,step_project _ _ (multiply_mem _ _ face_future (profile_future t f n (b n) l))]
    rfl

theorem chain_inner (t : ℕ → ℝ) (f : Cut → ℕ → Reading) (l : Steps) (n : ℕ) :
    ⟪(vacuum b).val n,(chain b t f l).val n⟫_ℂ =
      ((∫ σ, record t f n l 0 σ ∂(XY.freeState (b n)).toMeasure : ℝ) : ℂ) := by
  rw [chain_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [UniqueCFT.Entropy.Planar.vacuum_ae face (XY.freeState (b n)).toMeasure,
    profile_ae t f n (b n) l] with σ h₁ h₂
  change (unitVector (b n)).val σ = _ at h₁
  change inner ℂ ((unitVector (b n)).val σ) _ = _
  rw [h₁,h₂,RCLike.inner_apply]
  simp

def signal (f : Cut → ℕ → Reading) (k : Cut) : Hilbert b hv ht →L[ℂ] Hilbert b hv ht :=
  (k.c:ℂ) • readDigit b hv ht (f k)

variable {f : Cut → ℕ → Reading} (hf : ∀ k n, Fits t (rectangle k.d k.e) n (f k n))

theorem signal_self (f : Cut → ℕ → Reading) (k : Cut) :
    IsSelfAdjoint (signal b hv ht f k) := by
  rw [signal,IsSelfAdjoint,star_smul,(digit_self b hv ht (f k)).star_eq]
  simp

include hf

theorem signal_local (k : Cut) :
    signal b hv ht f k ∈ localNet b hv ht (rectangle k.d k.e) :=
  (localNet b hv ht _).toStarSubalgebra.smul_mem (digit_local b hv ht (hf k)).1 _

theorem signal_norm (k : Cut) : ‖signal b hv ht f k‖ ≤ k.c := by
  rw [signal,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos k.pos]
  exact mul_le_of_le_one_right k.pos.le (digit_local b hv ht (hf k)).2

theorem realize_chain (l : Steps) (hl : ∀ z ∈ l, 0 < z.1) :
    realize b hv ht (Lift.act (time b hv ht) (signal b hv ht f) l (origin b hv ht)) =
      embed b hv (vector U (chain b t f l)) := by
  induction l with
  | nil =>
    rw [Lift.act,one_apply_eq_self,realize_origin,chain,embed_vacuum]
  | cons z l ih =>
    obtain ⟨s,k⟩ := z
    have hs : 0 < s := hl (s,k) List.mem_cons_self
    have h := digit_action b hv ht (hf k) hs (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
    rw [Lift.act,mul_apply_eq_comp,mul_apply_eq_comp,signal,smul_apply,map_smul,map_smul,h,
      chain,map_smul,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
