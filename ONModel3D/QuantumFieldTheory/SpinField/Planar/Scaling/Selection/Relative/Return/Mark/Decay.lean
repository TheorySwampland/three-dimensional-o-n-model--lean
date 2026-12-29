module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Decay.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Experiment.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Gradient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! On an invariant packet the affine component of the root gradient
vanishes after the complete finite low band has been removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Mark

open Critical Filter Module StatisticalMechanics
open Reference Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open Meet.Restart.Layer (advance gradient gradient_apply difference difference_bound
  touch contribution contribution_bound contribution_regular norm_summable)
open Selection.Letter.Packet
open Selection.Letter.Packet.Field
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Letter.Packet.Field.Low (Setup Outer)
open Selection.Letter.Packet.Field.Low
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed fixedEigen)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular)
open NonGaussian (betaChi)
open scoped Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

private theorem gradient_bound (u : regular v.fixed) :
    ‖(gradient v.homogeneous v.estimates 0 u).val‖ ≤ 16 * size v.fixed 3 2 u.val := by
  let f (j : ℕ) := contribution v.fixed (move 0 (box j)) j u
  have hf : Summable fun j => ‖f j‖ := norm_summable v.fixed v.homogeneous 0 u
  have h₁ : ‖(touch v.fixed v.homogeneous 0 u).val‖ ≤ 8 * size v.fixed 3 2 u.val := by
    change ‖∑' j, f j‖ ≤ _
    refine (norm_tsum_le_tsum_norm hf).trans ?_
    rw [← (Moment.total v.fixed 3 2 le_rfl u).tsum_eq,← tsum_mul_left]
    refine hf.tsum_le_tsum (fun j => ?_) ((Moment.series v.fixed u 3 2 le_rfl).mul_left 8)
    exact (Moment.two_le le_rfl ((contribution_regular v.fixed _ j u).2 2)).trans
      (contribution_bound v.fixed v.homogeneous 0 u 2 le_rfl j le_rfl).2
  change ‖difference v.q 0 (touch v.fixed v.homogeneous 0 u).val‖ ≤ _
  exact (difference_bound 0 _).trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans_eq (by ring))

set_option maxRecDepth 1024 in
/-- An affine root-gradient orbit with no energy-three coordinate has
zero intercept and zero slope. All lower modes are removed in the same
symmetric regular packet before applying the moment decay. -/
theorem affine_gradient_zero (s : Setup v r) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (he : Outer v)
    {y : v.U.Sym v.fixed} (hy : ∀ i, (s.reading i).column y = 0) {b : regular v.fixed}
    (ha : ∀ n : ℕ,
      let P := v.U.reduced v.homogeneous v.estimates
      let δ := (gradient v.homogeneous v.estimates 0).comp (v.U.I v.fixed)
      δ ((P^n) y) = δ y + (n:ℝ) • b) :
    gradient v.homogeneous v.estimates 0 (v.U.I v.fixed y) = 0 ∧ b = 0 := by
  classical
  let P := v.U.reduced v.homogeneous v.estimates
  let δ := (gradient v.homogeneous v.estimates 0).comp (v.U.I v.fixed)
  let J i := (s.reading i).column
  obtain ⟨r',l,w,z,d,hw,_,hz,hcomplete⟩ := Low.basis v.system v.orthogonal
  let c (j : Fin l) := (he.observe (hz j).2.1.le (hz j).2.2).some
  let L j := (c j).column
  let a j := Low.Observation.factor m (d j)
  have hJ i x : J i (P x) = J i x := by
    change (s.reading i).column (v.U.reduced v.homogeneous v.estimates x) = (s.reading i).column x
    rw [(s.reading i).reduced (s.primary i),Low.Observation.factor_top (zero_lt_two.trans v.wide),one_smul]
  have hL j x : L j (P x) = a j • L j x :=
    (c j).reduced (Low.lowest (v := v) hν hS hp hQ (hz j).2.1.le (hz j).2.2) x
  have ha' j : a j ≠ 1 := Low.Observation.factor_ne (one_lt_two.trans v.wide) (hz j).2.1
  have haδ : ∀ n : ℕ, δ ((P^n) y) = δ y + (n:ℝ) • b := ha
  obtain ⟨u,hu,hul,huδ,huy⟩ := remove_low (E := ↥(v.U.Sym v.fixed)) (V := regular v.fixed)
    (ι := Fin r) (κ := Fin l) P δ J L a hJ hL ha' Finset.univ (y := y) (b := b) hy haδ
  have hcomp (x : space Q Δ) (hx : x ∈ fixed v.system v.orthogonal)
      (h₁ : ∀ i, ⟪x,s.vector i⟫ = 0) (h₂ : ∀ j, ⟪x,z j⟫ = 0) : x ∈ (band Q Δ)ᗮ := by
    apply hcomplete x hx _ h₂
    intro j
    let V := fixedEigen v.system v.orthogonal 3
    let wj : V := ⟨w j,hw j⟩
    have hwj : ∑ i, s.orthonormalBasis.repr wj i • s.vector i = w j := by
      simpa only [map_sum,map_smul,Submodule.subtype_apply,s.orthonormalBasis_vector] using!
        congrArg V.subtype (s.orthonormalBasis.sum_repr wj)
    rw [← hwj,inner_sum]
    simp only [real_inner_smul_right,h₁,mul_zero,Finset.sum_const_zero]
  let π := (v.U.I v.fixed).comp (v.U.C v.estimates)
  let W : regular v.fixed →ₗ[ℝ] ((Fin r → ℝ) × (Fin l → ℝ)) :=
    joint v.U v.estimates (LinearMap.pi J) (V := fun _ : Fin l => ℝ) L
  have hret (x : v.U.Sym v.fixed) : v.U.C v.estimates (v.U.I v.fixed x) = x :=
    DFunLike.congr_fun (v.U.retract v.estimates) x
  have hmem : v.U.I v.fixed u ∈ invisible π W := by
    constructor
    · exact congrArg (v.U.I v.fixed) (hret u)
    change W (v.U.I v.fixed u) = 0
    simp only [W,joint,LinearMap.comp_apply,hret,LinearMap.prod_apply]
    exact Prod.ext (funext hu) (funext fun j => hul j (Finset.mem_univ j))
  have hWctl : Controlled W :=
    Low.Observation.jointly (v := v) (p := fun _ : Fin r => 3) (y := s.vector)
      (q := d) (z := z) s.reading c
  have habs : Absolute (fun n : ℕ => ((advance v.homogeneous v.estimates)^n) (v.U.I v.fixed u)) := by
    refine Decays.absolute (hk := v.fixed) (V := (Fin r → ℝ) × (Fin l → ℝ))
      (P := advance v.homogeneous v.estimates) (π := π) (J := W) (x := v.U.I v.fixed u)
      (v.decays (Low.Observation.remainder s.reading c hcomp)) v.spatial
      (extends_advance v.homogeneous v.estimates) (retraction v.U v.estimates) hWctl ?_ hmem
    intro x
    simp only [W,π,joint,LinearMap.comp_apply,hret]
  have ht : Tendsto (fun n : ℕ => (δ ((P^n) u)).val) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := (habs 3 2 le_rfl).tendsto_atTop_zero.const_mul 16
    rw [mul_zero] at hh
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
    simp only [δ,LinearMap.comp_apply,P,v.U.reduced_power]
    exact gradient_bound (v := v) _
  have huv (n : ℕ) : (δ ((P^n) u)).val = (δ u).val + (n:ℝ) • b.val :=
    congrArg Subtype.val (huδ n)
  have ht' := (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  rw [sub_zero] at ht'
  have hbv : b.val = 0 := by
    have hc : Tendsto (fun _ : ℕ => b.val) atTop (𝓝 0) := ht'.congr fun n => by
      change (δ ((P^(n+1)) u)).val - (δ ((P^n) u)).val = b.val
      rw [huv (n+1),huv n,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
      abel
    exact tendsto_nhds_unique tendsto_const_nhds hc
  have hb : b = 0 := Subtype.ext hbv
  have hu₀ : (δ u).val = 0 := by
    have hc : Tendsto (fun _ : ℕ => (δ u).val) atTop (𝓝 0) :=
      ht.congr fun n => by rw [huv,hbv,smul_zero,add_zero]
    exact tendsto_nhds_unique tendsto_const_nhds hc
  exact ⟨(huy hb).symm.trans (Subtype.ext hu₀),hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Mark
end
