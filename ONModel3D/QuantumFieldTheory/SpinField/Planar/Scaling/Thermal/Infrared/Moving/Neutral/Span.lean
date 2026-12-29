module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Domain

/-! The normalized row carries the full internal orthogonal symmetry.
Contracting a fixed vector against its own coefficients gives a sum
of real squares. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Symmetry

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open Dose.Leg (Magnetic)
open Dose.Leg.Insert (neutral contracted)
open Stress (magneticExtension)
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {Δ : ℝ} {K : Kernel 2}

def reading (x : Magnetic K Δ) (a : Word) (i : Spin.Color a.length) : ℝ :=
  ⟪vector (magneticExtension K) Δ (Spin.recolor a i),x⟫_ℝ

def fixed (K : Kernel 2) (Δ : ℝ) : Submodule ℝ (Magnetic K Δ) where
  carrier := {x | ∀ a, Spin.Invariant (reading x a)}
  zero_mem' := by intro a U i; simp [reading]
  add_mem' := by
    intro x y hx hy a U i
    simp only [reading,inner_add_right,mul_add,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (hx a U i) (hy a U i)
  smul_mem' := by
    intro r x hx a U i
    simp only [reading,real_inner_smul_right]
    change r * reading x a i = _
    rw [hx a U i,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem fixed_closed : IsClosed (fixed K Δ : Set (Magnetic K Δ)) := by
  change IsClosed {v | ∀ a, Spin.Invariant (reading v a)}
  simp only [Spin.Invariant,Set.ofPred_forall]
  refine isClosed_iInter fun a => isClosed_iInter fun U =>
    isClosed_iInter fun i => isClosed_eq ?_ ?_
  · exact continuous_const.inner continuous_id
  · exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_const.inner continuous_id)

theorem separates : Projection.Separates (fixed K Δ) (contracted K Δ) := by
  intro v hv hz
  apply inner_vector_ext
  intro a
  rw [inner_zero_left,real_inner_comm]
  let t : Spin.Test := ⟨a,reading v a,hv a⟩
  have h := hz t
  rw [contracted,sum_inner] at h
  simp only [real_inner_smul_left] at h
  have h' : ∑ i, reading v a i * reading v a i = 0 := h
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (reading v a i))).mp
    h' a.label (Finset.mem_univ _)
  exact mul_self_eq_zero.mp e

variable {μ : Crossing.Spectrum} (r : Bond.Radial Q Δ μ)
    (ho : OrthogonalLaw (Q.map (fun ω => r.unit.val • ω)))

include ho in
theorem kernel_covariant {m n : ℕ} (U : Spin.Frame) (i : Spin.Color m) (j : Spin.Color n)
    {x : Config 2 (m+n)} (hx : Function.Injective x) :
    r.K (m+n) (Fin.append i j) x =
      ∑ k, ∑ l, Spin.coefficient U i k * Spin.coefficient U j l *
        r.K (m+n) (Fin.append k l) x := by
  have hl (l : Fin (m+n) → Fin 2) :=
    FirstZero.Ball.word_limit r.moments r.separated l hx Rotation.radius_tendsto
      (Rotation.probes_bump x)
  refine tendsto_nhds_unique (hl (Fin.append i j)) ((tendsto_finsetSum Finset.univ fun k _ =>
    tendsto_finsetSum Finset.univ fun l _ => (hl (Fin.append k l)).const_mul
      (Spin.coefficient U i k * Spin.coefficient U j l)).congr fun k => ?_)
  exact (Spin.word_covariant U ho r.moments i j (Rotation.probes x k)).symm

include ho in
private theorem prepare_mem
    (hc : (magneticExtension r.K).IsConformal (fun _ => Δ)) (t : Spin.Test) :
    contracted r.K Δ t ∈ fixed r.K Δ := by
  have hp (a b : Word) (U : Spin.Frame) (i : Spin.Color a.length) (j : Spin.Color b.length) :
      ⟪vector (magneticExtension r.K) Δ (Spin.recolor a i),
        vector (magneticExtension r.K) Δ (Spin.recolor b j)⟫_ℝ =
        ∑ k, ∑ l, Spin.coefficient U i k * Spin.coefficient U j l *
          ⟪vector (magneticExtension r.K) Δ (Spin.recolor a k),
            vector (magneticExtension r.K) Δ (Spin.recolor b l)⟫_ℝ := by
    simp only [inner_vector hc,pairing,spin,Stress.magneticExtension_spin,Spin.recolor]
    have h := kernel_covariant r ho U i j (a.joint_distinct b)
    refine (congrArg ((a.scale Δ)⁻¹ * ·) h).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
  intro a U i
  simp only [reading,contracted,inner_sum,real_inner_smul_right]
  exact t.fixed.contract _ (hp a t.a) U i

theorem neutral_of_spin {x : Magnetic (Reheat.componentKernel Q) Δ}
    (hS : IsRawField S) (hQ : Q ∈ Reheat.family S) (hs : Scales Q Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hc : Conformal (Reheat.componentKernel Q) Δ)
    (hx : ∀ a : Word, Spin.Invariant (fun i =>
      ⟪x,vector (magneticExtension (Reheat.componentKernel Q)) Δ (Spin.recolor a i)⟫_ℝ)) :
    x ∈ neutral (Reheat.componentKernel Q) Δ := by
  obtain ⟨μ,r,hK,_,ho⟩ := Wedge.Kernel.realization hS hQ hs hl hu hc
  obtain ⟨_,_,_,hr⟩ := hQ
  have hh := Sphere.conformal hr hS hs hc
  rw [← hK] at hh
  have he := separates.closed_span fixed_closed (prepare_mem r ho hh)
  rw [hK] at he
  rw [neutral,he]
  intro a
  rw [show reading x a = fun i =>
    ⟪x,vector (magneticExtension (Reheat.componentKernel Q)) Δ (Spin.recolor a i)⟫_ℝ
    from funext fun _ => real_inner_comm ..]
  exact hx a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Symmetry
end
