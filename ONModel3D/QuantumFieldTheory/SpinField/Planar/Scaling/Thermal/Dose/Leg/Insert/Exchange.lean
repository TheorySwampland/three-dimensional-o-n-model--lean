module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Gram

/-! Spin exchange on the separated kernel equates the two
real components of each neutral two-leg pairing, first for
finite tensors and then for their closed span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial hiding step
open Stress.Insertion.Radial.Buffer
open Stress.Geometry
open NonGaussian.Pairing
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Spectrum} {Δ : ℝ} {z : Point 2}

open Uniqueness.Rank.Radial hiding step
variable {m : ℕ} {c : Spin.Color m → ℝ}

open NonGaussian (betaChi)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ)
include hν hS hp hQ

theorem swap_kernel (e : Equiv.Perm (Fin 2)) {x : Config 2 m}
    (l : Fin m → Fin 2) (hx : Function.Injective x) :
    r.K m l x = r.K m (e ∘ l) x := by
  obtain ⟨_,_,hr,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hp hQ
  have hh := Color.kernel (Equator.Rigid.cluster_orthogonal hν hS hQ) hr.1 hk
    e (fun _ => true) l x hx
  simp [Color.coeff,direction] at hh
  erw [r.probe_kernel l hx,r.probe_kernel (e ∘ l) hx] at hh
  exact (div_left_inj₀ (pow_pos r.unit.property _).ne').mp hh

include h

theorem swap_pair (e : Equiv.Perm (Fin 2)) (a b : Word) :
    ⟪vector (magneticExtension r.K) Δ a,vector (magneticExtension r.K) Δ b⟫_ℝ =
    ⟪vector (magneticExtension r.K) Δ (Spin.recolor a (e ∘ a.label)),
      vector (magneticExtension r.K) Δ (Spin.recolor b (e ∘ b.label))⟫_ℝ := by
  rw [Neutral.Dipole.raw_inner h,Neutral.Dipole.raw_inner h]
  erw [swap_kernel hν hS hp hQ r e (Fin.append a.label b.label) (a.joint_distinct b),map_append]
  rfl

theorem swap_read (e : Equiv.Perm (Fin 2)) (a : Spin.Test) (b : Word) :
    ⟪contracted r.K Δ a,vector (magneticExtension r.K) Δ b⟫_ℝ =
    ⟪contracted r.K Δ a,vector (magneticExtension r.K) Δ (Spin.recolor b (e ∘ b.label))⟫_ℝ := by
  let g : Equiv.Perm (Spin.Color a.a.length) := Equiv.arrowCongr (Equiv.refl _) e
  rw [contracted,sum_inner,sum_inner]
  conv_rhs => rw [← Equiv.sum_comp g]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_smul_left,real_inner_smul_left,exchange a.fixed l e,
    swap_pair hν hS hp hQ r h e (Spin.recolor a.a l) b]
  rfl

theorem two_color {x : Magnetic r.K Δ} (hx : x ∈ neutral r.K Δ)
    {v w : Point 2} (hg : Good (![v,w] : Config 2 2)) :
    ⟪x,state (magneticExtension r.K) Δ ![0,0] ![v,w]⟫_ℝ =
    ⟪x,state (magneticExtension r.K) Δ ![1,1] ![v,w]⟫_ℝ := by
  let V (i : Fin 2) := state (magneticExtension r.K) Δ ![i,i] ![v,w]
  have hs : neutral r.K Δ ≤ (ℝ ∙ (V 0 - V 1))ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨a,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_right,sub_eq_zero]
    let b := hg.word ![0,0]
    let e := Equiv.swap (0:Fin 2) 1
    have hh := swap_read hν hS hp hQ r h e a b
    rw [vector_eq_state,vector_eq_state] at hh
    have hl : (Spin.recolor b (e ∘ b.label)).label = ![1,1] := by funext j; fin_cases j <;> rfl
    rw [hl] at hh
    exact hh
  exact sub_eq_zero.mp ((inner_sub_right ..).symm.trans
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hx)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
