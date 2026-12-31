module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Axis.Window

/-! Choose the maximum of the single-leg prediction norm multiplied
by its thermal level. A large maximum must be at a sublinear radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Sequence.Primary

open Critical Filter MeasureTheory Stress StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable)
open Length.Weak (level level_pos)
open Truncate (Strong)
open Maximum (strength strength_le strength_attained strength_sharp)
open scoped Topology

variable {ν : Collision.State} {s : Sequence ν} {K n : ℕ} {C δ : ℝ}

def Uniform (s : Sequence ν) (i K : ℕ) (C δ D : ℝ) (M : ℕ) : Prop :=
  ∀ A : ℕ, δ*s.n i ≤ A → Window s i K A C →
    ∀ z ∈ box (K*s.n i), ∀ y ∈ box (K*s.n i), 256*(A:ℝ) ≤ ‖y-z‖ →
    ∀ g : Flip, ∀ j : ℕ, M ≤ j → j ≤ A →
      Strong (s.β i) 128 (s.baseLeg i z y g) (4*j) (D*s.L i^2/level (s.β i) (4*j))

structure Peak (s : Sequence ν) (K : ℕ) (C δ : ℝ) (n : ℕ) where
  i : ℕ
  A : ℕ
  z : Site
  y : Site
  g : Flip
  j : ℕ
  late : n ≤ i
  window : Window s i K A C
  width : δ*s.n i ≤ A
  left : z ∈ box (K*s.n i)
  right : y ∈ box (K*s.n i)
  gap : 256*(A:ℝ) ≤ ‖y-z‖
  starts : n+1 ≤ j
  ends : j ≤ A
  large : ((n:ℝ)+1)*s.L i^2 <
    strength (s.β i) (s.baseLeg i z y g) (4*j) * level (s.β i) (4*j)
  best : ∀ k : ℕ, j ≤ k → k ≤ A →
    strength (s.β i) (s.baseLeg i z y g) (4*k) * level (s.β i) (4*k) ≤
    strength (s.β i) (s.baseLeg i z y g) (4*j) * level (s.β i) (4*j)

theorem peak (h : ¬ ∀ᶠ i in atTop, Uniform s i K C δ ((n:ℝ)+1) (n+1)) :
    Nonempty (Peak s K C δ n) := by
  obtain ⟨i,hi,hn⟩ := ((not_eventually.mp h).and_eventually (eventually_ge_atTop n)).exists
  unfold Uniform at hi
  push Not at hi
  obtain ⟨A,ha,hw,z,hz,y,hy,hg,g,r,hr,hr',hb⟩ := hi
  let f (j : ℕ) := strength (s.β i) (s.baseLeg i z y g) (4*j) * level (s.β i) (4*j)
  have he : r ∈ Finset.Icc r A := Finset.mem_Icc.mpr ⟨le_rfl,hr'⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.Icc r A) f ⟨r,he⟩
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  refine ⟨⟨i,A,z,y,g,j,hn,hw,ha,hz,hy,hg,hr.trans hl,hu,?_,
    fun k hk hk' => hmax k (Finset.mem_Icc.mpr ⟨hl.trans hk,hk'⟩)⟩⟩
  have hl' := (hw.legs z hz y hy (by linarith only [hg,Nat.cast_nonneg (α := ℝ) A])
    (4*r) (by omega) (by omega) g).1
  have ht := strength_attained (mul_pos hw.pos (L_pos hw.row)).le hl'.strong
  refine lt_of_lt_of_le ?_ (hmax r he)
  have hp := level_pos (Length.in_band hw.row.band) (show 0 < 4*r by omega)
  by_contra! hh
  exact hb (ht.2.weaken ((le_div_iff₀ hp).mpr hh))

namespace Peak

variable (d : Peak s K C δ n)

def R := 4*d.j

def leg := s.baseLeg d.i d.z d.y d.g

def N := strength (s.β d.i) d.leg d.R

def normalized := d.N⁻¹ • d.leg

theorem positive : 0 < d.R := Nat.mul_pos (by decide) ((Nat.succ_pos n).trans_le d.starts)

theorem bounded : d.R ≤ s.n d.i :=
  (Nat.mul_le_mul_left 4 d.ends).trans d.window.last

theorem level_pos' : 0 < level (s.β d.i) d.R :=
  level_pos (Length.in_band d.window.row.band) d.positive

theorem pos : 0 < d.N :=
  pos_of_mul_pos_left ((mul_pos (by positivity : 0 < (n:ℝ)+1) (sq_pos_of_pos (L_pos d.window.row))).trans
    d.large) d.level_pos'.le

theorem bound {r : ℕ} (hr : 0 < r) (hr' : r ≤ 4*d.A) :
    LegBound (s.β d.i) r d.leg (C*s.L d.i) :=
  (d.window.legs _ d.left _ d.right (by linarith only [d.gap,Nat.cast_nonneg (α := ℝ) d.A])
    _ hr hr' d.g).1

theorem upper : d.N ≤ C*s.L d.i :=
  strength_le (mul_pos d.window.pos (L_pos d.window.row)).le
    (d.bound d.positive (Nat.mul_le_mul_left 4 d.ends)).strong

theorem small {η : ℝ} (hη : 0 < η)
    (hn : C * Real.sqrt ((1/η)^3) < (n:ℝ)+1) : (d.R:ℝ) / s.n d.i < η := by
  rw [div_lt_iff₀ (Nat.cast_pos.mpr (s.pos _))]
  by_contra! h
  have hl := level_at d.window.row hη d.positive d.bounded h
  have hc := mul_le_mul d.upper hl d.level_pos'.le (mul_pos d.window.pos (L_pos d.window.row)).le
  have he : ((n:ℝ)+1)*s.L d.i^2 < C*Real.sqrt ((1/η)^3)*s.L d.i^2 :=
    d.large.trans_le (hc.trans_eq (by ring))
  exact he.not_ge (mul_le_mul_of_nonneg_right hn.le (sq_nonneg _))

theorem sharp : ¬ Strong (s.β d.i) 128 d.normalized d.R (1/2) := by
  intro h
  have ht := h.scale d.N
  rw [abs_of_pos d.pos,normalized,smul_inv_smul₀ d.pos.ne',← mul_div_assoc,mul_one] at ht
  exact strength_sharp d.pos ht

end Peak

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Sequence.Primary
end
