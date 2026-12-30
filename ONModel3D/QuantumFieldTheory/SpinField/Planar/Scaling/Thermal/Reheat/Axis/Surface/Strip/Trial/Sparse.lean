module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Mark.Four
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Mark.Sparse
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Thermal traces with one, three, or four marked times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Cycle

open StatisticalMechanics
open Cylinder.High (Torus)
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Light.Slab.Cycle
open Equator.Loop.Time.Light.Slab.Cycle renaming row → spinRow

variable (β : Length.Band)
private theorem marked_average (n : ℕ) (b d L : ℕ+)
    (X : ZMod L.val → Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ)
    (M : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ)
    (f : (Torus L b d → Angular.Bits n) → ℂ)
    (htrace : (word fun t => X t * Strip.Flat.layer β n b d).trace = M.trace)
    (hpath : ∀ u, (∏ t, Chess.ratio (Strip.Flat.layer β n b d) (X t) (spinRow u t) (spinRow u (t+1))) = f u) :
    M.trace / (Strip.Flat.Z β n L b d : ℂ) =
      Equator.Loop.Time.Light.Slab.Torus.averageWith Angular.canonical (β : ℝ) (Cylinder.High.box L b d) n f := by
  rw [← htrace, trace_ratio_div β n L b d X, funext hpath]

variable (n : ℕ) (b d L : ℕ+)

theorem average_one (X : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ) :
    let K := Strip.Flat.layer β n b d
    (X*K^L.val).trace / (Strip.Flat.Z β n L b d : ℂ) =
      Equator.Loop.Time.Light.Slab.Torus.averageWith Angular.canonical (β : ℝ) (Cylinder.High.box L b d) n
        (fun u => mark β X u 0) := by
  let F (t : ZMod L.val) : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ :=
    if t = 0 then X else 1
  refine marked_average β n b d L F _ _ ?_ ?_
  · have h := trace_one (Strip.Flat.layer β n b d) F fun t ht => by simp [F, ht]
    simpa [F] using h
  · intro u
    rw [mark, Nat.cast_zero, Finset.prod_eq_single_of_mem (0 : ZMod L.val) (Finset.mem_univ _)]
    · rw [show F 0 = X by simp [F]]
    · intro t _ ht
      exact ratio_unmarked β n L b d F (by simp [F, ht]) _ _

theorem average_three (A B C : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ)
    {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hlen : p+q+r = L.val) :
    let K := Strip.Flat.layer β n b d
    (A*K^p * B*K^q * C*K^r).trace / (Strip.Flat.Z β n L b d : ℂ) =
      Equator.Loop.Time.Light.Slab.Torus.averageWith Angular.canonical (β : ℝ) (Cylinder.High.box L b d) n
        (fun u => mark β A u 0 * mark β B u p * mark β C u (p+q)) := by
  let a : ZMod L.val := p
  let b' : ZMod L.val := ↑(p+q : ℕ)
  let F (t : ZMod L.val) : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ :=
    if t = 0 then A else if t = a then B else if t = b' then C else 1
  have h0a : 0 ≠ a := by
    simpa only [a, Nat.cast_zero] using period_cast_ne (L := L) hp (by omega)
  have h0b : 0 ≠ b' := by
    simpa only [b', Nat.cast_zero] using period_cast_ne (L := L) (a := 0) (b := p+q)
      (by omega) (by omega)
  have hab : a ≠ b' := period_cast_ne (by omega : p < p+q) (by omega)
  refine marked_average β n b d L F _ _ ?_ ?_
  · have h := trace_three (Strip.Flat.layer β n b d) F hp hq hr hlen fun t ht₀ ht₁ ht₂ => by
      change t ≠ a at ht₁
      change t ≠ b' at ht₂
      simp [F, ht₀, ht₁, ht₂]
    change _ =
      (F 0 * Strip.Flat.layer β n b d ^ p * F a * Strip.Flat.layer β n b d ^ q * F b' * Strip.Flat.layer β n b d ^ r).trace at h
    simpa [F, h0a.symm, h0b.symm, hab.symm] using h
  · intro u
    let g (X : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ) (t : ZMod L.val) :=
      Chess.ratio (Strip.Flat.layer β n b d) X (spinRow u t) (spinRow u (t+1))
    change (∏ t, g (F t) t) = _
    have g_one (t : ZMod L.val) : g 1 t = 1 :=
      Chess.ratio_one _ (layer_ne_zero β n b d) _ _
    calc
      _ = ∏ t, (if t = 0 then g A t else 1) * (if t = a then g B t else 1) *
            (if t = b' then g C t else 1) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        by_cases h₀ : t = 0
        · subst t
          simp [F, h0a, h0b]
        by_cases h₁ : t = a
        · subst t
          simp [F, h0a.symm, hab]
        by_cases h₂ : t = b'
        · subst t
          simp [F, h0b.symm, hab.symm]
        simp [F, h₀, h₁, h₂, g_one]
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq', mark, Nat.cast_zero, g, a, b']

theorem average_four (A B C D : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ)
    {p q r s : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hlen : p+q+r+s = L.val) :
    let K := Strip.Flat.layer β n b d
    (A*K^p * B*K^q * C*K^r * D*K^s).trace / (Strip.Flat.Z β n L b d : ℂ) =
      Equator.Loop.Time.Light.Slab.Torus.averageWith Angular.canonical (β : ℝ) (Cylinder.High.box L b d) n
        (fun u => mark β A u 0 * mark β B u p * mark β C u (p+q) * mark β D u (p+q+r)) := by
  let a : ZMod L.val := p
  let b' : ZMod L.val := ↑(p+q : ℕ)
  let c : ZMod L.val := ↑(p+q+r : ℕ)
  let F (t : ZMod L.val) : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ :=
    if t = 0 then A else if t = a then B else if t = b' then C else if t = c then D else 1
  have h0a : 0 ≠ a := by
    simpa only [a, Nat.cast_zero] using period_cast_ne (L := L) hp (by omega)
  have h0b : 0 ≠ b' := by
    simpa only [b', Nat.cast_zero] using period_cast_ne (L := L) (a := 0) (b := p+q)
      (by omega) (by omega)
  have h0c : 0 ≠ c := by
    simpa only [c, Nat.cast_zero] using period_cast_ne (L := L) (a := 0) (b := p+q+r)
      (by omega) (by omega)
  have hab : a ≠ b' := period_cast_ne (by omega : p < p+q) (by omega)
  have hac : a ≠ c := period_cast_ne (by omega : p < p+q+r) (by omega)
  have hbc : b' ≠ c := period_cast_ne (by omega : p+q < p+q+r) (by omega)
  refine marked_average β n b d L F _ _ ?_ ?_
  · have h := trace_four (Strip.Flat.layer β n b d) F hp hq hr hs hlen fun t ht₀ ht₁ ht₂ ht₃ => by
      change t ≠ a at ht₁
      change t ≠ b' at ht₂
      change t ≠ c at ht₃
      simp [F, ht₀, ht₁, ht₂, ht₃]
    change _ =
      (F 0 * Strip.Flat.layer β n b d ^ p * F a * Strip.Flat.layer β n b d ^ q *
        F b' * Strip.Flat.layer β n b d ^ r * F c * Strip.Flat.layer β n b d ^ s).trace at h
    simpa [F, h0a.symm, h0b.symm, h0c.symm,
      hab.symm, hac.symm, hbc.symm] using h
  · intro u
    let g (X : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ) (t : ZMod L.val) :=
      Chess.ratio (Strip.Flat.layer β n b d) X (spinRow u t) (spinRow u (t+1))
    change (∏ t, g (F t) t) = _
    have g_one (t : ZMod L.val) : g 1 t = 1 :=
      Chess.ratio_one _ (layer_ne_zero β n b d) _ _
    calc
      _ = ∏ t, (if t = 0 then g A t else 1) * (if t = a then g B t else 1) *
            (if t = b' then g C t else 1) * (if t = c then g D t else 1) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        by_cases h₀ : t = 0
        · subst t
          simp [F, h0a, h0b, h0c]
        by_cases h₁ : t = a
        · subst t
          simp [F, h0a.symm, hab, hac]
        by_cases h₂ : t = b'
        · subst t
          simp [F, h0b.symm, hab.symm, hbc]
        by_cases h₃ : t = c
        · subst t
          simp [F, h0c.symm, hac.symm, hbc.symm]
        simp [F, h₀, h₁, h₂, h₃, g_one]
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq', mark, Nat.cast_zero, g, a, b', c]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Cycle
end
