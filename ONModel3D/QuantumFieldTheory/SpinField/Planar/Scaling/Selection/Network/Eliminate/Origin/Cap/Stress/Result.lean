module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Primary
import Mathlib.Tactic.Linarith

/-! The stress tensor of every scale covariant cluster law, as a family of
primary vectors of energy three in the magnetic radial space. Its charges
generate the conformal algebra on all words of magnetic fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.CFT
open QFTInfra.Foundation
open Critical.Interaction (OrthogonalLaw Scales)
open Stress (Tensor magneticExtension magneticExtension_spin)
open Stress.Visible.Spin (Family Covariant)
open Stress.Insertion.Radial (Space Primary Band Good state spatial_state angles)
open Stress.Insertion.Radial.Mirror (active active_fields active_primary values Neutral)
open Stress.WardFlux.Single (LocalLaw Fields)
open Equator.Rigid (Measured normalizedKernel normalizedLaw normalized_analytic)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field.Radial
open Selection.Letter.Packet.Field.Annulus.Symmetry (action)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ}

/-- A stress tensor in the magnetic radial space. -/
structure Stress (s : System Q Δ) (T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)) : Prop where
  covariant : Covariant (angles s.geometry.conformal s.geometry.bounded 3) T
  neutral : ∀ i j, Neutral (T i j).val
  charges : LocalLaw (active (magneticExtension (normalizedKernel Q)) Δ (values T)) (normalizedKernel Q) Δ

private theorem swap_cases : ∀ e : Equiv.Perm (Fin 2), e = 1 ∨ e = Equiv.swap 0 1 := by decide

private theorem low_cut {G : ScalarStressKernel 2 (Fin 2)} (hc : G.IsConformal (fun _ => Δ))
    (hb : Stress.Insertion.Radial.BoundedOrbit G Δ) {v : Space G Δ} (hv : v ∈ Band G Δ 3) : cut hc hb 3 v = v := by
  let _ : CompleteSpace ↥(Band G Δ 3) := (Thermal.Infrared.Spin.closed_band hc hb 3).completeSpace_coe
  exact Submodule.starProjection_eq_self_iff.mpr hv

/-- The mean over the exchange of components is neutral. -/
theorem neutral_mean (s : System Q Δ) (ho : OrthogonalLaw (normalizedLaw Q)) {T : Family (space Q Δ)}
    (h : SpinTwo (magneticExtension (normalizedKernel Q)) Δ
      ((1/2 : ℝ) • (T + fun i j => action s ho exchange (T i j)))) (i j : Fin 3) :
    Neutral (((1/2 : ℝ) • (T + fun i j => action s ho exchange (T i j))) i j) := by
  let G := magneticExtension (normalizedKernel Q)
  let v : space Q Δ := ((1/2 : ℝ) • (T + fun i j => action s ho exchange (T i j))) i j
  have hv : action s ho exchange v = v := by
    change action s ho exchange ((1/2 : ℝ) • (T i j + action s ho exchange (T i j))) =
      (1/2 : ℝ) • (T i j + action s ho exchange (T i j))
    rw [map_smul,map_add,exchange_twice,add_comm]
  intro n l
  refine ⟨fun hl z hz _ => ?_,fun e z hz _ => ?_,fun z hz hz' => ?_⟩
  · rw [zero_mul]
    exact (h.internal i j).state hl hz
  · rw [one_mul,one_smul]
    rcases swap_cases e with rfl | rfl
    · rfl
    change ⟪v,state G Δ l z⟫ = ⟪v,state G Δ (Equiv.swap 0 1 ∘ l) z⟫
    rw [← exchange_state s ho l hz,← exchange_inner,hv]
  have h₁ := (h.turn (-1) (by simp) i j).trans (Parity.rotate_neg _ i j)
  have h₂ : ((-1 : Tensor).mulVec ∘ z) = (-1 : ℝ) • z := by
    funext k
    simp [Matrix.neg_mulVec]
  have h₃ := Stress.Insertion.Radial.spatial_inner s.geometry.conformal (Q := (-1 : Tensor)) (by simp)
    v (state G Δ l z)
  rw [one_mul,← h₂,← spatial_state s.geometry.conformal (Q := (-1 : Tensor)) (by simp) l hz]
  exact h₃.symm.trans (congrArg (⟪·,_⟫) h₁)

/-- Every scale covariant cluster law has a stress tensor. -/
theorem exists_stress_of_scales {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ) (s : System Q Δ) :
    ∃ T, Stress s T ∧ SpinTwo (magneticExtension (normalizedKernel Q)) Δ (fun i j => (T i j).val) := by
  let G := magneticExtension (normalizedKernel Q)
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  obtain ⟨ho,_,_,_⟩ := Interior.records hν hS hp hQ
  obtain ⟨q,hq,hg⟩ := Parity.gain hν
  have hg' : Stress.Insertion.Radial.Mirror.Gain (Stress.Insertion.Radial.spin G) Δ q :=
    (hg hS hp hQ hs).magnetic fun m l x _ => congrFun (magneticExtension_spin _ m l) x
  obtain ⟨T,hT,hsol⟩ := solve hν hS hp hQ s hs
  have hpt : Pointed Q Δ T := fun l _ hP _ _ hy =>
    point_law s (normalized_analytic hν hS hp hQ) hT hsol l hP hy
  let U : Family (space Q Δ) := fun i j => action s ho exchange (T i j)
  have hU : U ∈ tensors G Δ := by
    have h := low_mem hc hb (s.finite 3) hg' hq (exchange_spinTwo s ho hT.1)
    rwa [show (fun i j => cut hc hb 3 (action s ho exchange (T i j))) = U from
      funext fun i => funext fun j => low_cut hc hb (exchange_eigen s ho (hT.2 i j).1).band] at h
  let V : Family (space Q Δ) := (1/2 : ℝ) • (T + U)
  have hV : V ∈ tensors G Δ := Submodule.smul_mem _ _ (Submodule.add_mem _ hT hU)
  have hVp : Pointed Q Δ V := hpt.mean s hT hU (hpt.swap s ho hT)
  let W : Family (Primary G Δ 3) := fun i j => ⟨V i j,hV.2 i j⟩
  have hcov : Covariant (angles hc hb 3) W := Parity.covariant hc hb W
    (fun i j => Subtype.ext (hV.1.symmetric i j)) (Subtype.ext (by
      rw [Submodule.coe_sum]
      exact hV.1.trace)) hV.1.turn
  have hn : ∀ i j, Neutral (W i j).val := neutral_mean s ho hV.1
  have hf : Fields (active G Δ (values W)) := active_fields hc hb hcov
  exact ⟨W,⟨hcov,hn,localLaw_of_moved hf (active_primary hc hb hcov hn)
    (scalar_of_conformal hc fun m l z _ => congrFun (magneticExtension_spin _ m l) z)
    (moved_of_pointed hf hVp)⟩,hV.1⟩

theorem exists_stress {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p)
    (hQ : Q ∈ clusterLaws ν S p) :
    ∃ T, Stress (of_measured hν hS hp hw hQ) T := by
  obtain ⟨T,hT,_⟩ := exists_stress_of_scales hν hS hp hQ (hw.primary hν hS hp hQ).2.1 (of_measured hν hS hp hw hQ)
  exact ⟨T,hT⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
