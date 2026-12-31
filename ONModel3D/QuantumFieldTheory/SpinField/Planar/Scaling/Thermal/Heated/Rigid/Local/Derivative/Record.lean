module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Correction

/-! A selected first difference has a nonzero normalized reading and first-order growth under integer dilations. The selection also controls the pole coefficients of a compensating primary reading. -/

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

structure Record (s : Sequence ν) (d : Fin 3) (K : ℕ) (C H δ c D : ℝ) where
  i : ℕ
  x : Site
  y : Site
  A : ℕ
  r : ℕ
  j : ℕ
  v : ℤ
  len : ℕ
  setup : Setup s i K A x y C H δ
  first : 2 ≤ r
  positive : 0 < c
  bounded : 0 < D
  selected : Selected (score s i x y d) r A c D j v
  lower : 128*j ≤ len
  upper : len ≤ 128*j+1
  parity : 2 ∣ v+(len:ℤ)

namespace Record

variable {d : Fin 3} {H c D : ℝ} (a : Record s d K C H δ c D)

def centre := a.x + shift d a.v

def pole := vector d a.len

def cost := price s a.i a.x a.y d a.j a.v

def gain := score s a.i a.x a.y d a.j a.v

def step : ℝ := (a.j:ℝ) / s.n a.i

def plain := legAt s a.i a.x a.y d a.v

def correction := adjust s a.i a.centre a.y d (s.ratio a.i a.x a.y) a.pole

def normalized := a.cost⁻¹ • a.plain

def adjusted := a.cost⁻¹ • a.correction

theorem radius : 2 ≤ a.j := a.first.trans a.selected.first

theorem step_pos : 0 < a.step :=
  div_pos (Nat.cast_pos.mpr (show 0 < a.j from lt_of_lt_of_le (by decide : 0 < 2) a.radius)) (Nat.cast_pos.mpr (s.pos _))

theorem gain_pos : 0 < a.gain := a.positive.trans_le a.selected.lower

theorem level_pos_at {k : ℕ} (hk : 1 ≤ k) : 0 < level (s.β a.i) (k*(4*a.j)) :=
  level_pos (Length.in_band a.setup.window.row.band)
    (Nat.mul_pos hk (by have := a.radius; omega))

theorem local_pos : 0 < level (s.β a.i) (4*a.j) := by
  simpa using a.level_pos_at (k := 1) le_rfl

theorem identity : a.gain*a.step*s.L a.i^2 = a.cost*level (s.β a.i) (4*a.j) :=
  a.setup.score_mul d a.radius _

theorem cost_pos : 0 < a.cost := by
  have hp := mul_pos (mul_pos a.gain_pos a.step_pos) (sq_pos_of_pos (Sequence.L_pos a.setup.window.row))
  rw [a.identity] at hp
  exact pos_of_mul_pos_left hp a.local_pos.le

theorem real : Axial.RealPart a.normalized := by
  have hh := a.setup.leg_bound d (v := a.v) (a.selected.offset.trans (by exact_mod_cast a.selected.last))
    (r := 1) le_rfl (by have := a.setup.window.first; omega)
  exact (hh.scale a.cost⁻¹).real

theorem alternating : Axial.Alternating d a.normalized := by
  intro k hk X hX
  have hh : Axial.Alternating d a.plain := s.signedLeg_alternating _ _ _ _ _
  simp only [normalized,Pi.smul_apply,smul_eq_mul,hh k hk X hX,mul_neg]

theorem nonzero : ¬ Strong (s.β a.i) 128 a.normalized (4*a.j) (1/2) := by
  intro h
  have hh := h.scale a.cost
  rw [normalized,smul_smul,mul_inv_cancel₀ a.cost_pos.ne',one_smul,
    abs_of_pos a.cost_pos,mul_one_div] at hh
  exact Maximum.strength_sharp a.cost_pos hh

theorem grown (hk : 1 ≤ k) (ha : k*a.j ≤ a.A) :
    LegBound (s.β a.i) (k*(4*a.j)) a.normalized
      (D*k*(level (s.β a.i) (4*a.j)/level (s.β a.i) (k*(4*a.j)))) := by
  have hj : a.j ≤ k*a.j := Nat.le_mul_of_pos_left _ hk
  have hv := a.selected.offset.trans (show (a.j:ℤ) ≤ (k*a.j:ℕ) by exact_mod_cast hj)
  have hx := a.setup.leg_bound d (v := a.v) (hv.trans (by exact_mod_cast ha))
    (r := 4*(k*a.j)) (by have := a.radius; omega) (by omega)
  have hh := a.setup.sharp d (a.radius.trans hj) ha hv
  have hl := a.selected.upper _ (a.selected.first.trans hj) ha _ hv
  have hs := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((k*a.j:ℕ):ℝ)/s.n a.i by positivity)
  have he := mul_le_mul_of_nonneg_right hs (sq_nonneg (s.L a.i))
  rw [a.setup.score_mul d (a.radius.trans hj),Nat.cast_mul,mul_div_assoc] at he
  have he' : price s a.i a.x a.y d (k*a.j) a.v * level (s.β a.i) (4*(k*a.j)) ≤
      D*k*(a.cost*level (s.β a.i) (4*a.j)) := by
    rw [← a.identity]
    exact he.trans_eq (by unfold gain step; ring)
  rw [show k*(4*a.j) = 4*(k*a.j) by ring]
  have hb : LegBound (s.β a.i) (4*(k*a.j)) a.plain (price s a.i a.x a.y d (k*a.j) a.v) :=
    ⟨hx.reader,hx.real,hh.2⟩
  refine (hb.scale a.cost⁻¹).weaken ?_
  have hp : 0 < level (s.β a.i) (4*(k*a.j)) :=
    level_pos (Length.in_band a.setup.window.row.band) (by have := a.radius; omega)
  rw [abs_of_pos (inv_pos.mpr a.cost_pos),inv_mul_le_iff₀ a.cost_pos,
    ← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hp]
  exact he'.trans_eq (by ring)

theorem coefficients (hr : 65*a.j ≤ a.A) (g : Flip) :
    |s.ratio a.i (a.centre+g.act a.pole) a.y - s.ratio a.i a.x a.y| ≤
      65*C*H*D*a.gain*a.step := by
  obtain ⟨l,hl,hl',he⟩ := pole_step (by have := a.radius; omega)
    a.selected.offset a.lower a.upper a.parity d g
  have he' : a.centre+g.act a.pole = a.x+vector d (2*l) ∨
      a.centre+g.act a.pole = a.x-vector d (2*l) := by
    rw [centre,pole,add_assoc,sub_eq_add_neg]
    exact he.imp (congrArg (a.x+·)) (congrArg (a.x+·))
  obtain ⟨v,hv,h⟩ := a.setup.compare d (a.radius.trans hl) (hl'.trans hr) he'
  have hc := a.setup.window.pos
  have hh := a.setup.probe_pos
  have hd := a.bounded
  have hg := a.gain_pos
  have hu := a.selected.upper l (a.selected.first.trans hl) (hl'.trans hr) v hv
  have ht : (l:ℝ)/s.n a.i ≤ 65*a.step := by
    rw [step,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl') (Nat.cast_nonneg _)
  refine h.trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hu (mul_pos hc hh).le)
    ht (by positivity) (mul_pos (mul_pos hc hh) (mul_pos hd hg)).le).trans_eq (by unfold gain; ring)

end Record
end Derivative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
