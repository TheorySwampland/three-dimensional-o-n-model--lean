module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Linear
import Mathlib.Tactic.Linarith

/-! Every centered cubic fixed point of the genuine posterior on
regular letter tests is a top potential. Fixedness kills the lower
readings. The high remainder has summable iterates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Critical MeasureTheory NonGaussian Reference
open Selection.Meet.Reading
open Selection.Letter.Packet Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Low
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen fixed)
open Selection.Meet.Restart
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Setup v r)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Outer v)

theorem top_pair {z y : space Q Δ} (hy : y ∈ fixedEigen v.system v.orthogonal 3)
    (hz : ∀ i, ⟪z,s.vector i⟫ = 0) : ⟪z,y⟫ = 0 := by
  let u := fun i => ⟪y,s.vector i⟫
  have h : y - s.state u = 0 :=
    s.complete _ (Submodule.sub_mem _ hy (s.state_mode u)) fun i => by
      rw [inner_sub_left,s.state_read]
      exact sub_self _
  rw [sub_eq_zero.mp h,Setup.state,inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right,hz,mul_zero]

private theorem fixed_zero {q : Letters A} {K : Channel (width m) A} {hk : K.push q = q}
    {Γ : Type} [Group Γ] [Fintype Γ] (U : Layer.Cubic Γ K q) (e : Orbit.Estimates hk)
    (hh : Homogeneous q) {l : ℕ} (J : U.Sym hk →ₗ[ℝ] (Fin r → ℝ))
    (L : ∀ _ : Fin l, U.Sym hk →ₗ[ℝ] ℝ)
    (hb : Controlled (Selection.Letter.Packet.joint U e J (V := fun _ : Fin l => ℝ) L))
    (ht : SpatialTail (Layer.advance hh e))
    (hd : Selection.Letter.Packet.Decays (Layer.advance hh e)
      (Selection.Letter.Packet.high U e J (V := fun _ : Fin l => ℝ) L))
    (x : U.Sym hk) (hf : Layer.advance hh e (U.I hk x) = U.I hk x)
    (hx : J x = 0) (hy : ∀ i, L i x = 0) : U.I hk x = 0 := by
  have h (x) : U.C e (U.I hk x) = x := DFunLike.congr_fun (U.retract e) x
  let H := Selection.Letter.Packet.joint U e J (V := fun _ : Fin l => ℝ) L
  let π := (U.I hk).comp (U.C e)
  have he (y) : H (π y) = H y := by
    simp only [H,π,Selection.Letter.Packet.joint,LinearMap.comp_apply,h]
  have hm : U.I hk x ∈ invisible π H := by
    constructor
    · rw [show π (U.I hk x) = U.I hk (U.C e (U.I hk x)) from rfl,h]
    rw [show H (U.I hk x) = (J.prod (LinearMap.pi L)) (U.C e (U.I hk x)) from rfl,h]
    exact Prod.ext hx (funext hy)
  have h₁ := Selection.Letter.Packet.Decays.absolute
    (hk := hk) (P := Layer.advance hh e) (x := U.I hk x) (π := π) (J := H) hd
    ht (extends_advance hh e) (retraction U e) hb he hm
  have ht := h₁.summable.tendsto_atTop_zero
  have hpow (j : ℕ) : (Layer.advance hh e ^ j) (U.I hk x) = U.I hk x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ',mul_apply_eq_comp,ih,hf]
  simp only [hpow] at ht
  exact Subtype.ext (tendsto_nhds_unique tendsto_const_nhds ht)

include hν hS hp hQ he s

private theorem vanishes (x : regular v.fixed) (hx : x ∈ v.U.Sym v.fixed)
    (hf : Layer.advance v.homogeneous v.estimates x = x)
    (hz : ∀ i, (s.reading i).read x = 0) : x = 0 := by
  obtain ⟨_,l,z,y,t,hm,_,hy,hspan⟩ := Low.basis v.system v.orthogonal
  let c := fun j => (he.observe (hy j).2.1.le (hy j).2.2).some
  have hspan' (w) (hw : w ∈ fixed v.system v.orthogonal)
      (ha : ∀ i, ⟪w,s.vector i⟫ = 0) (hb : ∀ i, ⟪w,y i⟫ = 0) :=
    hspan w hw (fun i => top_pair s (hm i) ha) hb
  have hlow (i) : (c i).read x = 0 := by
    have h₀ := Low.lowest (v := v) hν hS hp hQ (hy i).2.1.le (hy i).2.2
    have h := (c i).collect h₀ x
    rw [hf] at h
    have hne := Observation.factor_ne (one_lt_two.trans v.wide) (hy i).2.1
    exact (mul_eq_zero.mp (show (Observation.factor m (t i) - 1) * (c i).read x = 0 by
      rw [sub_mul,one_mul,← h,sub_self])).resolve_left (sub_ne_zero.mpr hne)
  have hd := v.decays (Observation.remainder s.reading c hspan')
  exact fixed_zero v.U v.estimates v.homogeneous (LinearMap.pi fun i => (s.reading i).column)
    (fun i => (c i).column) (Observation.jointly s.reading c) v.spatial hd ⟨x,hx⟩ hf
    (funext hz) hlow

theorem fixed_potential (x : regular v.fixed) (hx : x ∈ v.U.Sym v.fixed)
    (hf : Layer.advance v.homogeneous v.estimates x = x) (hne : x ≠ 0) :
    ∃ u : Fin r → ℝ, u ≠ 0 ∧ x = s.potential u := by
  let u := fun i => (s.reading i).read x
  refine ⟨u,fun h => hne (vanishes s hν hS hp hQ he x hx hf (congrFun h)),?_⟩
  apply sub_eq_zero.mp
  refine vanishes s hν hS hp hQ he _ (Submodule.sub_mem _ hx (s.symmetric u)) ?_ ?_
  · rw [map_sub,hf,s.fixed]
  intro i
  rw [map_sub,s.read_top]
  exact sub_self _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
