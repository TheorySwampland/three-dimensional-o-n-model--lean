module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Symmetry.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Read.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Early
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Gain

/-! No mode at energy two is even under the internal reflections and odd under the
inversion of space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Stress Meet.Reading MeasureTheory
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Annulus.Symmetry (action eigen eigen_finite mem_eigen eigen_le_band
  action_eigen_starProjection action_vector factor moved)
open Stress.Insertion.Radial (Eigen Word vector inner_vector_ext)
open Stress.Insertion.Radial.Mirror (Internal SpatialOdd Balanced antipode)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedKernel)
open LocalTest (regular)
open Recovery.Letter.Restart.Symmetry (Group3 Space)
open NonGaussian (betaChi)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}

local notation "Turns" => Recovery.Letter.Restart.Symmetry.Spin

/-- The inversion of space. -/
def inversion : Space := ⟨1,fun _ => true⟩

/-- The reflection of one internal direction. -/
def mirror (c : Fin 2) : Turns := ⟨1,fun j => decide (j = c)⟩

theorem inversion_square : inversion*inversion = 1 :=
  Recovery.Letter.Restart.Symmetry.Signed.ext rfl fun _ => rfl

local notation "K" => magneticExtension (normalizedKernel Q)

private theorem word_unique (x y : Word) (hn : x.length = y.length) (hl : HEq x.label y.label)
    (hp : HEq x.point y.point) : x = y := by
  cases x
  cases y
  cases hn
  cases hl
  cases hp
  rfl

private theorem mirror_vector (c : Fin 2) (w : Word) :
    action v.system v.orthogonal (1,mirror c) (vector K Δ w) =
      (∏ k, if w.label k = c then (-1:ℝ) else 1) • vector K Δ w := by
  have hm : moved (1,mirror c) w = w := by
    have h₁ := Letter.Packet.Field.Annulus.Symmetry.moved_point (1,mirror c) w
    rw [map_one] at h₁
    exact word_unique (moved (1,mirror c) w) w rfl HEq.rfl (heq_of_eq h₁)
  rw [action_vector,hm]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  change (if decide (w.label k = c) = true then (-1:ℝ) else 1) = _
  simp only [decide_eq_true_eq]

private theorem inversion_vector (w : Word) :
    action v.system v.orthogonal (inversion,1) (vector K Δ w) = vector K Δ (antipode w) := by
  have hm : moved (inversion,1) w = antipode w := by
    have h₁ := Letter.Packet.Field.Annulus.Symmetry.moved_point (inversion,1) w
    have h₂ : (moved (inversion,1) w).label = w.label := rfl
    have h₃ : (antipode w).point = -w.point := rfl
    have h₄ : (moved (inversion,1) w).point = -w.point := h₁
    exact word_unique (moved (inversion,1) w) (antipode w) rfl HEq.rfl (heq_of_eq (h₄.trans h₃.symm))
  rw [action_vector,hm,Letter.Packet.Field.Annulus.Symmetry.factor_one,one_smul]

theorem odd_zero {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f)
    {x : space Q Δ} (hx : x ∈ eigen Q Δ 2) (hi : ∀ R : Turns, action v.system v.orthogonal (1,R) x = x)
    (ho : action v.system v.orthogonal (inversion,1) x = -x) : x = 0 := by
  obtain ⟨q,hq,hg⟩ := Equator.Rigid.Special.Parity.gain hν
  have hg' := (hg hS hf hQ (Meet.Restart.scales v.system.covariance)).magnetic fun m l x _ =>
    congrFun (magneticExtension_spin (normalizedKernel Q) m l) x
  refine hg'.zero v.system.geometry.conformal v.system.geometry.bounded (eigen_le_band 2 hx) hq ?_ ?_
  · intro w hw
    obtain ⟨c,hc⟩ := not_forall.mp hw
    have h₁ := (action v.system v.orthogonal (1,mirror c)).inner_map_map x (vector K Δ w)
    rw [hi,mirror_vector (v := v),real_inner_smul_right] at h₁
    have h₂ : ((∏ k, if w.label k = c then (-1:ℝ) else 1)-1)*⟪x,vector K Δ w⟫ = 0 := by linarith
    exact (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hc)
  · intro w
    have h₁ := (action v.system v.orthogonal (inversion,1)).inner_map_map x (vector K Δ w)
    rw [ho,inversion_vector (v := v),inner_neg_left] at h₁
    linarith

private theorem read_turned {d : ℝ} {w : space Q Δ} (hw : Eigen K Δ d w) (g : Group3) :
    Controlled ((Band.read v hw).comp (v.U.onTest v.fixed g)) := by
  obtain ⟨k,p,hp,C,hC,h⟩ := Band.read_controlled v hw
  refine ⟨k,p,hp,C,hC,fun x => (h _).trans_eq ?_⟩
  congr 1
  refine tsum_congr fun j => ?_
  change _ * lpNorm _ _ _ = _ * lpNorm _ _ _
  rw [v.U.onTest_apply,v.U.operator_slice,v.U.operator_lp]

/-- The readings at energy two, averaged with the odd character of the inversion. -/
theorem odd_reading {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f)
    {w : space Q Δ} (hw : Eigen K Δ 2 w) (x : regular v.fixed) :
    ∑ R : Turns, (Band.read v hw (v.U.onTest v.fixed (1,R) x)-
      Band.read v hw (v.U.onTest v.fixed (inversion,R) x)) = 0 := by
  let _ : FiniteDimensional ℝ (eigen Q Δ 2) := eigen_finite v.system 2
  let T (g : Group3) := action v.system v.orthogonal g
  have hlocal (n : ℕ) : ∑ R : Turns, (Band.read v hw (v.U.onTest v.fixed (1,R) (piece x n))-
      Band.read v hw (v.U.onTest v.fixed (inversion,R) (piece x n))) = 0 := by
    obtain ⟨g,hg⟩ := v.representative (piece x n) (piece_local x n)
    let F := (v.cylinder g).read v.system
    let Y := ∑ R : Turns, (T (1,R) F-T (inversion,R) F)
    let P := (eigen Q Δ 2).starProjection Y
    have hY (R : Turns) : T (1,R) Y = Y := by
      change T (1,R) (∑ R', _) = _
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft R) _ _ fun R' => ?_
      rw [map_sub]
      have h₁ (u : Space) : T (1,R) (T (u,R') F) = T (u,R*R') F := by
        have h₂ : T ((1,R)*(u,R')) F = T (1,R) (T (u,R') F) := by
          change action v.system v.orthogonal ((1,R)*(u,R')) F = _
          rw [map_mul]
          rfl
        rw [← h₂,Prod.mk_mul_mk,one_mul]
      rw [h₁,h₁]
      rfl
    have hY' : T (inversion,1) Y = -Y := by
      change T (inversion,1) (∑ R', _) = -∑ R', _
      rw [map_sum,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun R' _ => ?_
      rw [map_sub,neg_sub]
      have h₁ (u : Space) : T (inversion,1) (T (u,R') F) = T (inversion*u,R') F := by
        have h₂ : T ((inversion,1)*(u,R')) F = T (inversion,1) (T (u,R') F) := by
          change action v.system v.orthogonal ((inversion,1)*(u,R')) F = _
          rw [map_mul]
          rfl
        rw [← h₂,Prod.mk_mul_mk,one_mul]
      rw [h₁,h₁,mul_one,inversion_square]
    have hP : P = 0 := by
      refine odd_zero (v := v) hν hS hf hQ (Submodule.starProjection_apply_mem _ _) (fun R => ?_) ?_
      · exact (action_eigen_starProjection v.system v.orthogonal 2 (1,R) Y).trans (congrArg _ (hY R))
      · refine (action_eigen_starProjection v.system v.orthogonal 2 (inversion,1) Y).trans ?_
        exact (congrArg _ hY').trans (map_neg _ _)
    have hr (g' : Group3) : Band.read v hw (v.U.onTest v.fixed g' (piece x n)) =
        (Model.ball n).val^(2:ℝ)*⟪T g' F,w⟫ := by
      rw [Band.read_cylinder v hw (Low.onTest v hg g'),Low.rotated]
    simp only [hr]
    have h₁ : ⟪Y,w⟫ = 0 := by
      have h₂ := (eigen Q Δ 2).inner_left_of_mem_orthogonal (mem_eigen.mpr hw)
        ((eigen Q Δ 2).sub_starProjection_mem_orthogonal Y)
      rw [inner_sub_left,sub_eq_zero] at h₂
      rw [h₂]
      change ⟪P,w⟫ = 0
      rw [hP,inner_zero_left]
    have h₃ : ⟪Y,w⟫ = ∑ R : Turns, (⟪T (1,R) F,w⟫-⟪T (inversion,R) F,w⟫) := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun R _ => inner_sub_left _ _ _
    simp only [← mul_sub]
    rw [← Finset.mul_sum,← h₃,h₁,mul_zero]
  have hs := hasSum_sum (s := (Finset.univ : Finset Turns)) fun R _ =>
    ((read_turned hw (1,R)).read_sum x).sub ((read_turned hw (inversion,R)).read_sum x)
  refine hs.unique ?_
  have h₀ : (fun n => ∑ R : Turns, (((Band.read v hw).comp (v.U.onTest v.fixed (1,R))) (piece x n)-
      ((Band.read v hw).comp (v.U.onTest v.fixed (inversion,R))) (piece x n))) = fun _ => 0 := funext hlocal
  rw [h₀]
  exact hasSum_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
