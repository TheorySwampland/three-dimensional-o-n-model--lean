module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Terminal

/-! The zero-leg response vanishes on the actual heated realization.
There is no need to displace a magnetic leg or take a short-distance
expansion in this branch. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal

open Critical Heat Filter NonGaussian
open Reheat (profile)
open scoped Topology

variable {N : ℕ} {s B E κ : ℝ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {T : ℕ → ℝ} {t : ℝ} {P Q : FieldLaw 2}

theorem vacuum (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hz : Tendsto (fun i => rate betaChi T m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (hs : Far N s) (x : Table N s) (hn : x.n = 0) (κ : ℝ) :
    x.value P κ = 0 := by
  have hi (j : Fin (2*x.n)) : False := by have := j.isLt; omega
  have hne : x.left ≠ x.right :=
    (hs.separated x (z := 0) (by rw [norm_zero]; positivity)).1
  have hconn := Origin.connected_le hν hS hp h hT ht (Sign.neutral x.n)
    x.factors.injective (fun j => (hi j).elim) (fun j => (hi j).elim) hne
  have hzero (y z) : Origin.residueLimit P (Sign.neutral x.n) x.x y z = 0 :=
    Finset.sum_eq_zero fun j _ => (hi j).elim
  rw [hzero,hzero,add_zero,zero_div] at hconn
  have he := le_antisymm hconn.2 hconn.1
  rw [Origin.connected, Reheat.kernel_radial hν hS hp h hT ht hz _
    (sub_ne_zero.mpr hne),sub_eq_zero] at he
  have hpos := hg.positive _ (Collision.radius_pos (sub_ne_zero.mpr hne))
  rw [Table.value,show x.marked P x.x = x.plain P x.x from
    (div_eq_iff hpos.ne').mpr (he.trans (mul_comm ..)),sub_self,mul_zero]

def emptyTrial (m : Marking ν t u) (s w : ℝ) (hB : 0 ≤ B) : Trial m s B w 0 where
  direction := 0
  count := fun _ => 0
  charge := fun _ => Fin.elim0
  weight := fun _ => Fin.elim0
  center := fun _ => 0
  arity := 0
  K := Fin.elim0
  compact := fun i => Fin.elim0 i
  g := fun _ _ => 0
  f := fun _ => 0
  linear := by simp [Angle.linear]
  square := by simp [Angle.square]
  measurable := Eventually.of_forall fun _ => MeasureTheory.aestronglyMeasurable_const
  lattice := by
    refine ⟨1/2,0,by norm_num,by norm_num,le_rfl,Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => ?_⟩
    simp
  separated := fun _ _ => tendsto_const_nhds
  split := by
    refine ⟨1/4,2,0,11,0,by norm_num,by norm_num,by norm_num,by norm_num,le_rfl,
      by simpa,Eventually.of_forall fun _ _ => ?_,Eventually.of_forall fun _ _ => ?_⟩ <;> simp

def emptyContraction (hB : 2 ≤ B) (hE : 0 ≤ E) : Contraction 0 0 B E where
  roots := []
  stable := by simp [Dyadic.Stable]
  q := 0
  ratio := zero_lt_one
  H := 0
  error := by simpa using div_nonneg hE zero_le_two
  Z := 1
  x := fun _ => 1
  y := fun _ => 1
  first := tendsto_const_nhds
  second := tendsto_const_nhds
  residual := by simp [Dyadic.Remainder,Dyadic.eliminate]
  markedResidual := by simp [Dyadic.Remainder,Dyadic.eliminate]
  U := fun _ _ => 1
  A := fun _ _ => 1
  scale := fun _ => 1
  unmarked := by simp
  marked := by simp
  size := ⟨1,zero_le_one,fun _ _ => le_of_eq (abs_one),by simpa [Dyadic.price] using one_le_two.trans hB⟩
  lower := by simpa using hB
  initial := 0
  start := by simp
  weight := by simpa using hE
  bound := fun _ _ _ => by simpa using one_le_two.trans hB
  order := 0
  derivative := by
    intro j x _
    refine ⟨0,0,Fin.elim0,Fin.elim0,Fin.elim0,2,0,
      (hasDerivAt_const x (1:ℝ)).hasDerivWithinAt,
      (hasDerivAt_const x (1:ℝ)).hasDerivWithinAt,?_⟩
    have hb := zero_le_two.trans hB
    exact ⟨by norm_num,by simpa,by simp,by simp,fun i => Fin.elim0 i,by simp; positivity⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal
