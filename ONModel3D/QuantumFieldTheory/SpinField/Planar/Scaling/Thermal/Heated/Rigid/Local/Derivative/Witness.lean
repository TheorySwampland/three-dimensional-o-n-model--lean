module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark.Placement

/-! Choose the test step only after the finite set of separated placement estimates has been fixed. Its fraction of the row tends to zero slowly enough to pay for the derivative normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

namespace Derivative

def Placement (s : Sequence ν) (i K : ℕ) (t : ℝ) : Prop :=
  ∀ x ∈ box (K*s.n i), ∀ y ∈ box (K*s.n i), ∀ z ∈ box (K*s.n i),
    t*s.n i ≤ ‖x-y‖ → t*s.n i ≤ ‖x-z‖ → t*s.n i ≤ ‖y-z‖ →
    |Mark.gap (s.law i) (dipole (s.a i) (s.b i)) z 0 (dipole x y)| ≤
      t^2*s.L i^4*Unit.p ν (s.n i)*s.N i

def Failure (s : Sequence ν) (i K : ℕ) (δ ε : ℝ) : Prop :=
  ¬ ∃ r : ℕ, 0 < r ∧ 2*(r:ℝ) ≤ δ*s.n i ∧
    ∀ x ∈ box (K*s.n i), ∀ y ∈ box (K*s.n i), δ*s.n i ≤ ‖x-y‖ →
      ∀ j : Fin 3, |s.ratio i (x+vector j (2*r)) y - s.ratio i x y| ≤ ε*r/s.n i

structure Witness (s : Sequence ν) (i K : ℕ) (η ε t : ℝ) (d : Fin 3)
    (x y : Site) (A r : ℕ) : Prop where
  first : x ∈ box (K*s.n i)
  last : y ∈ box (K*s.n i)
  apart : 512*(A:ℝ) ≤ ‖y-x‖
  width : 4*A ≤ s.n i
  large : η*s.n i ≤ A
  lower : t*s.n i ≤ r
  upper : (r:ℝ) ≤ 2*t*s.n i
  size : 2 ≤ r
  fits : r ≤ A
  miss : ε*r/s.n i < |s.ratio i (x+vector d (2*r)) y - s.ratio i x y|
  marks : Placement s i (K+1) t

variable {η t : ℝ} {i : ℕ}

private theorem witness (hf : Failure s i K δ ε) (hd : 1024*η ≤ δ)
    (hη : 8*η ≤ 1) (ht : 0 < t) (hu : t ≤ η)
    (hl : 2 ≤ t*s.n i) (hp : Placement s i (K+1) t) :
    ∃ d x y A r, Witness s i K η ε t d x y A r := by
  let r := ⌈t*s.n i⌉₊
  let A := ⌊2*η*s.n i⌋₊
  have hn : 0 < (s.n i:ℝ) := Nat.cast_pos.mpr (s.pos i)
  have he := mul_le_mul_of_nonneg_right hu hn.le
  have ha := mul_le_mul_of_nonneg_right hd hn.le
  have hb := mul_le_mul_of_nonneg_right hη hn.le
  have h₀ : t*s.n i ≤ r := Nat.le_ceil _
  have h₁ : (r:ℝ) ≤ 2*t*s.n i := by
    linarith only [hl,Nat.ceil_lt_add_one (mul_pos ht hn).le]
  have h₂ : (A:ℝ) ≤ 2*η*s.n i := Nat.floor_le (by have := ht.trans_le hu; positivity)
  have h₃ : 2*η*s.n i < (A:ℝ)+1 := Nat.lt_floor_add_one _
  have hr : 2 ≤ r := by exact_mod_cast hl.trans h₀
  have hr' : r ≤ A := by
    apply Nat.le_floor
    exact h₁.trans (by linarith only [he])
  have hfit : 2*(r:ℝ) ≤ δ*s.n i := by linarith only [ha,he,h₁,hl]
  have hx : ¬ ∀ x ∈ box (K*s.n i), ∀ y ∈ box (K*s.n i), δ*s.n i ≤ ‖x-y‖ →
      ∀ j : Fin 3, |s.ratio i (x+vector j (2*r)) y - s.ratio i x y| ≤ ε*r/s.n i :=
    fun h => hf ⟨r,by omega,hfit,h⟩
  push Not at hx
  obtain ⟨x,hx,y,hy,hxy,d,hh⟩ := hx
  refine ⟨d,x,y,A,r,hx,hy,?_,?_,?_,h₀,h₁,hr,hr',hh,hp⟩
  · rw [norm_sub_rev]; linarith only [ha,h₂,hxy]
  · exact_mod_cast (show 4*(A:ℝ) ≤ s.n i by linarith only [hb,h₂])
  · linarith only [h₃,he,hl]

structure Sample (s : Sequence ν) (d : Fin 3) (K : ℕ) (η ε : ℝ) where
  index : ℕ → ℕ
  x : ℕ → Site
  y : ℕ → Site
  r : ℕ → ℕ
  A : ℕ → ℕ
  t : ℕ → ℝ
  late : Tendsto index atTop atTop
  grows : Tendsto r atTop atTop
  pos : ∀ n, 0 < t n
  limit : Tendsto t atTop (𝓝 0)
  data : ∀ n, Witness s (index n) K η ε (t n) d (x n) (y n) (A n) (r n)

theorem sample (hf : ∃ᶠ i in atTop, Failure s i K δ ε)
    (hd : 1024*η ≤ δ) (hη : 8*η ≤ 1) (hpos : 0 < η)
    (hp : ∀ t > (0:ℝ), ∀ᶠ i in atTop, Placement s i (K+1) t) :
    ∃ d, Nonempty (Sample s d K η ε) := by
  let t (n : ℕ) := η / ((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have hu (n : ℕ) : t n ≤ η := div_le_self hpos.le (by simp)
  have he (n : ℕ) : ∃ d : Fin 3, ∃ i ≥ n, ∃ x y A r, n ≤ r ∧
      Witness s i K η ε (t n) d x y A r := by
    have hl := (tendsto_natCast_atTop_atTop.comp s.late).const_mul_atTop (ht n)
    obtain ⟨i,hi,hni,hp',hl'⟩ := (hf.and_eventually
      ((eventually_ge_atTop n).and ((hp _ (ht n)).and (hl.eventually_ge_atTop ((n:ℝ)+2))))).exists
    change (n:ℝ)+2 ≤ t n*s.n i at hl'
    obtain ⟨d,x,y,A,r,h⟩ := witness hi hd hη (ht n) (hu n)
      (by linarith only [hl',Nat.cast_nonneg (α := ℝ) n]) hp'
    exact ⟨d,i,hni,x,y,A,r,by exact_mod_cast (show (n:ℝ) ≤ r by linarith only [hl',h.lower]),h⟩
  obtain ⟨d,hd'⟩ := frequently_exists.mp (Eventually.of_forall (f := atTop) he).frequently
  obtain ⟨v,hv,hh⟩ := exists_seq_forall_of_frequently hd'
  choose i hi x y A r hr hw using hh
  have hl : Tendsto t atTop (𝓝 0) := by
    simpa only [t,← mul_div_assoc,mul_one,mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul η
  exact ⟨d,⟨⟨i,x,y,r,A,t ∘ v,tendsto_atTop_mono hi hv,tendsto_atTop_mono hr hv,
    fun n => ht _,hl.comp hv,hw⟩⟩⟩

end Derivative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
