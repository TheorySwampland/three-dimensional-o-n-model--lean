module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Cut

/-! At its least visible energy an invariant potential is read by
one vector of the invariant eigenspace. All readings at smaller
energies vanish. The potential itself need not be stationary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Reference Meet.Reading Filter Finset
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field Letter.Packet.Field.Low
open Letter.Packet.Field.Plane (partialSum partial_local)
open Annulus.Symmetry (fixed fixedEigen fixedEigen_finite mem_eigen)
open Stress.Insertion.Radial (Lowest UnitRadius flow flow_symm band_mono)
open Stress (magneticExtension)
open Equator.Rigid (normalizedKernel)
open LocalTest (regular)
open NonGaussian (betaChi)
open scoped RealInnerProductSpace Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z w : space Q Δ}

theorem table (v : Model Q Δ m A) (x : regular v.fixed) :
    ∃ f : ∀ N : ℕ, (↥(box N) → A) → ℝ,
      ∀ N, (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) (f N) :=
  ⟨fun N => (v.representative _ (partial_local v x N)).choose,
    fun N => (v.representative _ (partial_local v x N)).choose_spec⟩

theorem approach (a : Observation v d w) (x : regular v.fixed)
    {f : ∀ N : ℕ, (↥(box N) → A) → ℝ}
    (hf : ∀ N, (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) (f N)) :
    Tendsto (fun N => (Model.ball N).val^d * ⟪(v.cylinder (f N)).read v.system,w⟫)
      atTop (𝓝 (a.read x)) := by
  have ht := (a.controlled.read_sum x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ht.congr fun N => ?_
  rw [← a.local_read (hf N)]
  exact (map_sum a.read _ _).symm

theorem riesz (he : Outer v) (hd : d ≤ 3) (x : regular v.fixed) :
    ∃ z ∈ fixedEigen v.system v.orthogonal d,
      ∀ w ∈ fixedEigen v.system v.orthogonal d, ∀ a : Observation v d w,
        a.read x = ⟪z,w⟫ := by
  obtain ⟨f,hf⟩ := table v x
  have := fixedEigen_finite v.system v.orthogonal d
  let B := stdOrthonormalBasis ℝ (fixedEigen v.system v.orthogonal d)
  let b := fun i => (he.observe hd (B i).property).some
  let z := ∑ i, (b i).read x • B i
  refine ⟨z.val,z.property,fun w hw a => ?_⟩
  let y : fixedEigen v.system v.orthogonal d := ⟨w,hw⟩
  have h₂ := tendsto_finsetSum (univ : Finset (Fin _)) fun i _ =>
    (approach (b i) x hf).const_mul ⟪B i,y⟫
  have hz : ⟪z.val,w⟫ = ∑ i, ⟪B i,y⟫ * (b i).read x := by
    have h := map_sum (fixedEigen v.system v.orthogonal d).subtype
      (fun i => (b i).read x • B i) univ
    change z.val = ∑ i, (b i).read x • (B i).val at h
    rw [h,sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left,mul_comm]
    rfl
  rw [hz]
  refine tendsto_nhds_unique (approach a x hf) (h₂.congr fun N => ?_)
  have hy : w = ∑ i, ⟪B i,y⟫ • (B i).val := by
    have h := congrArg (fixedEigen v.system v.orthogonal d).subtype (B.sum_repr' y)
    rw [map_sum] at h
    exact h.symm
  conv_rhs => rw [hy]
  rw [inner_sum,mul_sum]
  exact sum_congr rfl fun i _ => by rw [real_inner_smul_right]; ring

theorem apart (s : Radial.System Q Δ) {t p : ℝ} (h : t ≠ p) {u w : space Q Δ}
    (hu : Stress.Insertion.Radial.Eigen (magneticExtension (normalizedKernel Q)) Δ t u)
    (hw : Stress.Insertion.Radial.Eigen (magneticExtension (normalizedKernel Q)) Δ p w) : ⟪u,w⟫ = 0 := by
  have ht : UnitRadius (1/2) := by constructor <;> norm_num
  have he := flow_symm s.geometry.conformal s.geometry.bounded ht u w
  rw [hu _ ht,hw _ ht,real_inner_smul_left,real_inner_smul_right] at he
  have hn : (1/2:ℝ)^t ≠ (1/2:ℝ)^p := by
    rcases h.lt_or_gt with h | h
    · exact (Real.rpow_lt_rpow_of_exponent_gt ht.1 (by norm_num) h).ne'
    exact (Real.rpow_lt_rpow_of_exponent_gt ht.1 (by norm_num) h).ne
  exact (mul_eq_mul_right_iff.mp he).resolve_left hn

theorem levels (v : Model Q Δ m A) :
    {t : ℝ | t ≤ 3 ∧ ∃ w ∈ fixedEigen v.system v.orthogonal t, w ≠ 0}.Finite := by
  obtain ⟨r,l,z,y,p,hz,_,hy,hb⟩ := basis v.system v.orthogonal
  refine ((Set.finite_range p).insert 3).subset ?_
  rintro t ⟨ht,w,hw,hn⟩
  by_contra h
  rw [Set.mem_insert_iff,Set.mem_range,not_or,not_exists] at h
  have he := mem_eigen.mp hw.1
  refine hn (inner_self_eq_zero.mp ((band Q Δ).inner_left_of_mem_orthogonal
    (band_mono ht he.band) (hb w hw.2 (fun i => ?_) (fun i => ?_))))
  · exact apart v.system h.1 he (mem_eigen.mp (hz i).1)
  exact apart v.system (Ne.symm (h.2 i)) he (mem_eigen.mp (hy i).2.2.1)

structure Leading (v : Model Q Δ m A) (x : regular v.fixed) (d : ℝ) (z : space Q Δ) :
    Prop where
  symmetric : x ∈ v.U.Sym v.fixed
  low : d ≤ 3
  mode : z ∈ fixedEigen v.system v.orthogonal d
  lowest : Lowest z
  below : ∀ {t : ℝ} {w : space Q Δ}, t < d → w ∈ fixedEigen v.system v.orthogonal t →
    ∀ a : Observation v t w, a.read x = 0
  read : ∀ {w : space Q Δ}, w ∈ fixedEigen v.system v.orthogonal d →
    ∀ a : Observation v d w, a.read x = ⟪z,w⟫

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem leading (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Outer v) (hx : x ∈ v.U.Sym v.fixed)
    (hd : d ≤ 3) (hw : w ∈ fixedEigen v.system v.orthogonal d)
    (a : Observation v d w) (hn : a.read x ≠ 0) :
    ∃ (t : ℝ) (z : space Q Δ), t ≤ d ∧ z ≠ 0 ∧ Leading v x t z := by
  let V := {t : ℝ | t ≤ 3 ∧ ∃ w ∈ fixedEigen v.system v.orthogonal t,
    ∃ a : Observation v t w, a.read x ≠ 0}
  have hV : V.Finite := by
    refine (levels v).subset ?_
    rintro t ⟨ht,w,hw,a,ha⟩
    refine ⟨ht,w,hw,?_⟩
    rintro rfl
    obtain ⟨z,_,hz⟩ := riesz he ht x
    exact ha (by rw [hz 0 hw a,inner_zero_right])
  obtain ⟨t,ht⟩ := hV.exists_minimal ⟨d,hd,w,hw,a,hn⟩
  obtain ⟨z,hz,hr⟩ := riesz he ht.prop.1 x
  refine ⟨t,z,?_,?_,⟨hx,ht.prop.1,hz,lowest (v := v) hν hS hp hQ ht.prop.1 hz,?_,hr _⟩⟩
  · by_contra h
    exact h (ht.le_of_le ⟨hd,w,hw,a,hn⟩ (le_of_not_ge h))
  · rintro rfl
    obtain ⟨_,w,hw,a,ha⟩ := ht.prop
    exact ha (by rw [hr w hw a,inner_zero_left])
  intro r w hr' hw a
  by_contra h
  exact hr'.not_ge (ht.le_of_le ⟨hr'.le.trans ht.prop.1,w,hw,a,h⟩ hr'.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
