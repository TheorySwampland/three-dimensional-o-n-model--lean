module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Tangent
public import Mathlib.Order.Filter.Curry

/-! Smooth the common insertion points first. At each fixed
smoothing scale the finite XY polynomial identifies the first
coefficient from single-copy readings. Uniform convergence in
the shrinking support then suffices to pass to a point insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Replica

open Filter MeasureTheory
open scoped Topology InnerProductSpace

section Average

variable {E ι : Type} {l : Filter ι} {F : MatrixElement E} {W : ι → Window E}

def Concentrates (l : Filter ι) (W : ι → Window E) (F : MatrixElement E) : Prop :=
  ∀ v w, Tendsto (fun z : Σ i, Fin (W i).size => (W z.1).entry z.2 v w)
    (l.comap Sigma.fst) (𝓝 (F v w))

theorem Concentrates.average (h : Concentrates l W F) (x y : E) :
    Tendsto (fun i => (W i).average x y) l (𝓝 (wedge F x y)) := by
  have hh : Tendsto (fun z : Σ i, Fin (W i).size => wedge ((W z.1).entry z.2) x y)
      (l.comap Sigma.fst) (𝓝 (wedge F x y)) :=
    ((h (some x) (some y)).mul (h none none)).sub
      ((h (some x) none).mul (h none (some y)))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_comap.mp (Metric.tendsto_nhds.mp hh _ (half_pos hε))] with i hi
  rw [Real.dist_eq]
  have he : (W i).average x y - wedge F x y =
      ∑ j, (W i).weight j * (wedge ((W i).entry j) x y - wedge F x y) := by
    simp only [Window.average,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
      (W i).total,one_mul]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs ..).trans_lt ((Finset.sum_le_sum
    (g := fun j => (W i).weight j * (ε/2)) ?_).trans_lt ?_)
  · intro j _
    rw [abs_mul,abs_of_nonneg ((W i).positive j)]
    exact mul_le_mul_of_nonneg_left ((Real.dist_eq _ _).symm.trans_lt
      (hi ⟨i,j⟩ rfl)).le ((W i).positive j)
  rw [← Finset.sum_mul,(W i).total,one_mul]
  exact half_lt_self hε

private theorem outer [l.NeBot] {f : ℕ × ι → ℝ} {g : ℕ → ℝ} {z : ℝ}
    (h : Tendsto f (atTop.curry l) (𝓝 z))
    (hg : ∀ n, Tendsto (fun i => f (n,i)) l (𝓝 (g n))) :
    Tendsto g atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_curry_iff.mp (Metric.tendsto_nhds.mp h _ (half_pos hε))] with n hn
  exact (le_of_tendsto ((hg n).dist (tendsto_const_nhds (x := z)))
    (hn.mono fun _ hi => hi.le)).trans_lt (half_lt_self hε)

end Average

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ProperCone ℝ E} {S : Set E} {F : MatrixElement E}

/-- At each fixed width the regularized insertion acts linearly on
the endpoint state and maps the generators to the positive cone.
There is no derivative bound in the width parameter. -/
structure Smooth (C : ProperCone ℝ E) (S : Set E) (F : MatrixElement E) where
  Label : Type
  tail : Filter Label
  active : tail.NeBot
  table : ℕ × Label → Window E
  separate : Concentrates (atTop.curry tail) table F
  normal : ∀ n x y, Tendsto (fun i => (table (n,i)).moment 0 x y) tail (𝓝 ⟪x,y⟫_ℝ)
  project : ∀ n t, ∃ A : E →L[ℝ] E, (∀ y ∈ S, A y ∈ C) ∧
    ∀ x y, Tendsto (fun i => (table (n,i)).moment t x y) tail (𝓝 ⟪x,A y⟫_ℝ)

namespace Smooth

variable (W : Smooth C S F)

theorem coefficient (n : ℕ) :
    ∃ T U : E →L[ℝ] E,
      (∀ x y, Tendsto (fun i => (W.table (n,i)).average x y) W.tail (𝓝 ⟪x,T y⟫_ℝ)) ∧
      ∀ y ∈ S, ∀ t : ℝ, y + t • T y + (t*t) • U y ∈ C := by
  let _ := W.active
  obtain ⟨P,_,hp⟩ := W.project n 1
  obtain ⟨M,_,hm⟩ := W.project n (-1)
  let T := (1/2:ℝ) • (P-M)
  let U := (1/2:ℝ) • (P+M) - 1
  have ht (x y : E) : Tendsto (fun i => (W.table (n,i)).average x y) W.tail (𝓝 ⟪x,T y⟫_ℝ) := by
    have he : ⟪x,T y⟫_ℝ = (⟪x,P y⟫_ℝ - ⟪x,M y⟫_ℝ) / 2 := by
      simp only [T,smul_apply,sub_apply,
        real_inner_smul_right,inner_sub_right]
      ring
    rw [he]
    exact (((hp x y).sub (hm x y)).div_const 2).congr fun i => (W.table (n,i)).derivative x y
  refine ⟨T,U,ht,fun y hy t => ?_⟩
  obtain ⟨A,hA,ha⟩ := W.project n t
  suffices he : A y = y + t • T y + (t*t) • U y by rw [← he]; exact hA y hy
  refine ext_inner_left ℝ fun x => ?_
  have he : ⟪x,U y⟫_ℝ = (⟪x,P y⟫_ℝ + ⟪x,M y⟫_ℝ)/2 - ⟪x,y⟫_ℝ := by
    simp only [U,smul_apply,sub_apply,
      add_apply,one_apply_eq_self,inner_sub_right,
      real_inner_smul_right,inner_add_right]
    ring
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,he]
  refine tendsto_nhds_unique (ha x y) ?_
  have hq := (((hp x y).add (hm x y)).div_const 2).sub (W.normal n x y)
  exact (((W.normal n x y).add ((ht x y).const_mul t)).add (hq.const_mul (t*t))).congr
    fun i => ((W.table (n,i)).interpolation x y t).symm

include W in
theorem compress [FiniteDimensional ℝ E] (hg : Generates C S) :
    ∃ T U : E →L[ℝ] E, (∀ x y, ⟪x,T y⟫_ℝ = wedge F x y) ∧
      ∀ y ∈ S, ∀ t : ℝ, y + t • T y + (t*t) • U y ∈ C := by
  let _ := W.active
  choose T U ht hu using W.coefficient
  refine compress_limit (l := atTop) (v := fun n x y => ⟪x,T n y⟫_ℝ) hg (fun x y => ?_)
    (.of_forall fun n => ⟨T n,U n,fun _ _ => rfl,hu n⟩)
  exact outer (W.separate.average x y) (fun n => ht n x y)

end Smooth

/-- Single-copy readings of a neutral insertion p with the two-leg
word held at the inner endpoint. The last entry is the mean of
the two sign choices of p. -/
def joined (p x z : E) (a b : ℝ) : MatrixElement E
  | none, none => a
  | none, some _ => b
  | some y, none => ⟪y,p⟫_ℝ
  | some y, some _ => ⟪y,x+z⟫_ℝ / 2

/-- The projected dipole at a fixed smoothing width can have any
normalization along its line. No second-order coefficient is fixed. -/
structure Insert (C : ProperCone ℝ E) (q p x z : E) (a b : ℝ) where
  Label : Type
  tail : Filter Label
  active : tail.NeBot
  table : ℕ × Label → Window E
  separate : Concentrates (atTop.curry tail) table (joined p x z a b)
  normal : ∀ n, ∃ c : ℝ, ∀ y, Tendsto (fun i => (table (n,i)).moment 0 y q)
    tail (𝓝 ⟪y,c • q⟫_ℝ)
  project : ∀ n t, ∃ u ∈ C, ∀ y, Tendsto (fun i => (table (n,i)).moment t y q)
    tail (𝓝 ⟪y,u⟫_ℝ)

namespace Insert

variable {q p x z : E} {a b : ℝ} (W : Insert C q p x z a b)

theorem coefficient (hq : q ∈ C) (n : ℕ) :
    ∃ v ∈ velocities C.convex hq,
      ∀ y, Tendsto (fun i => (W.table (n,i)).average y q) W.tail (𝓝 ⟪y,v⟫_ℝ) := by
  let _ := W.active
  obtain ⟨c,hc⟩ := W.normal n
  obtain ⟨P,_,hp⟩ := W.project n 1
  obtain ⟨M,_,hm⟩ := W.project n (-1)
  let v := (1/2:ℝ) • (P-M)
  let u := (1/2:ℝ) • (P+M) - c • q
  have ht (y : E) : Tendsto (fun i => (W.table (n,i)).average y q)
      W.tail (𝓝 ⟪y,v⟫_ℝ) := by
    have he : ⟪y,v⟫_ℝ = (⟪y,P⟫_ℝ - ⟪y,M⟫_ℝ) / 2 := by
      rw [show v = (1/2:ℝ) • (P-M) from rfl,real_inner_smul_right,inner_sub_right]
      ring
    rw [he]
    exact (((hp y).sub (hm y)).div_const 2).congr fun i => (W.table (n,i)).derivative y q
  refine ⟨v,rebase (a := c) (w := u) hq ?_,ht⟩
  intro t
  obtain ⟨r,hr,hr'⟩ := W.project n t
  suffices he : r = c • q + t • v + (t*t) • u by rw [← he]; exact hr
  refine ext_inner_left ℝ fun y => ?_
  have he : ⟪y,u⟫_ℝ = (⟪y,P⟫_ℝ + ⟪y,M⟫_ℝ)/2 - ⟪y,c • q⟫_ℝ := by
    unfold u
    rw [inner_sub_right,real_inner_smul_right,inner_add_right]
    ring
  rw [inner_add_right,inner_add_right,real_inner_smul_right _ v,real_inner_smul_right _ u,he]
  refine tendsto_nhds_unique (hr' y) ?_
  have hu := (((hp y).add (hm y)).div_const 2).sub (hc y)
  exact (((hc y).add ((ht y).const_mul t)).add (hu.const_mul (t*t))).congr
    fun i => ((W.table (n,i)).interpolation y q t).symm

private def read (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →ₗ[ℝ] (E → ℝ) where
  toFun v y := ⟪y,v⟫_ℝ
  map_add' := fun _ _ => funext fun _ => inner_add_right _ _ _
  map_smul' := fun _ _ => funext fun _ => real_inner_smul_right _ _ _

include W in
theorem insert [FiniteDimensional ℝ E] (hq : q ∈ C) :
    ∃ w : E, ∀ t : ℝ, q + t • ((a/2) • (x+z) - b • p) + (t*t) • w ∈ C := by
  let _ := W.active
  choose v hv ht using W.coefficient hq
  let V := velocities C.convex hq
  let u := (a/2) • (x+z) - b • p
  have hm : read E u ∈ V.map (read E) := by
    suffices hl : Tendsto (fun n => read E (v n)) atTop (𝓝 (read E u)) by
      exact (V.map (read E)).isClosed_of_finiteDimensional.mem_of_tendsto hl
        (.of_forall fun n => ⟨v n,hv n,rfl⟩)
    refine tendsto_pi_nhds.mpr fun y => ?_
    have he : read E u y = wedge (joined p x z a b) y q := by
      change ⟪y,u⟫_ℝ = _
      simp only [u,inner_sub_right,real_inner_smul_right,wedge,joined]
      ring
    rw [he]
    exact outer (W.separate.average y q) (fun n => ht n y)
  obtain ⟨v',hv',he⟩ := hm
  have h' : v' = u := ext_inner_left ℝ fun y => congrFun he y
  rw [h'] at hv'
  exact hv'

end Insert

/-- Supply the complete insertion rule from smooth tests of
individual words and opposite-sign partners. -/
def words [FiniteDimensional ℝ E] {s : E}
    (I : ℕ → Type) (state : ∀ k, I k → E)
    (hp : ∀ k i, state k i ∈ C) (hd : ∀ i, ∃ a : ℝ, state 0 i = a • s)
    (ht : Submodule.span ℝ {x | ∃ k i, state k i = x} = ⊤)
    (h : ∀ k i, ∃ (q : I 0) (p : I k) (a b : ℝ) (z : E), a ≠ 0 ∧ z ∈ C ∧
      Nonempty (Insert C (state 0 q) (state k p) (state (k+1) i) z a b)) :
    Words C s := by
  refine ⟨I,state,hp,hd,ht,?_⟩
  intro k i
  obtain ⟨q,p,a,b,z,ha,hz,⟨W⟩⟩ := h k i
  obtain ⟨w,hw⟩ := W.insert (hp _ q)
  exact ⟨q,p,a/2,b,z,w,div_ne_zero ha two_ne_zero,hz,hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Replica
end
