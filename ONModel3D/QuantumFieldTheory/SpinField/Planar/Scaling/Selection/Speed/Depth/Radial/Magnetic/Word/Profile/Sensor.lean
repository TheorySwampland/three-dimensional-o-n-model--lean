module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Lens

/-! The two linear readings realize all three normalized
single-leg entries exactly. The marginal is recovered by a
fiber sum under the zeroth-order law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset WordJet PowerSeries
open Reference (Letters)
open Meet.Mixing (mean)
open scoped Classical

namespace Panel
variable {A X σ Y : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype Y]
    {T : Panel A} {i : T.I}
    (U : ℤ → Reference.Expansion σ A X) (s : σ) (n : ℤ)
    (p : Letters A) (x : X)

local notation "G" => Profile.test U s n
local notation "P" => mean p (sites T)

variable (L : Lens T i Y)
    (hq : T.Positive (base ∘ Profile.test U s n)) (hu : T.Positive (mean p T.sites))
local notation "W" => T.ordinary G P (test_graded U s n) hq hu

namespace Lens

section
omit [Fintype Y]

def single (y : Y) :=
  probe U s n p x (L.joint y) (fun j => (Real.sqrt (base (G (T.pair i))))⁻¹ * L.mark j)

def referenceRead :=
  probe U s n p x L.pair (fun j => (base (G (T.pair i)))⁻¹ * L.product j)

theorem fiber_mass (y : Y) :
    WordJet.fiber ((W).table x) L.key y = base (G (T.marginal (L.point y) i)) := by
  change ∑ o ∈ T.atoms with L.key o = y, coeff 0 (G (T.joint o) 0) =
    coeff 0 (G (T.marginal (L.point y) i) 0)
  rw [← map_sum,test_sum]
  exact congrArg (fun f => coeff 0 (G f 0)) (funext (L.fiber y))

theorem read_eq (o : T.Ω) :
    ((W).table x).leg o i =
      (T.input G P (test_graded U s n) hq hu (L.point (L.key o)) i x).forecast := by
  change (T.input G P (test_graded U s n) hq hu o i x).forecast = _
  simp only [input,scale,L.located o,L.marked o]

theorem marginal_eq (y : Y) :
    let a := T.input G P (test_graded U s n) hq hu (L.point y) i x
    WordJet.fiber ((W).table x) L.key y * a.mass = (L.single U s n p x y).mass ∧
    C (WordJet.fiber ((W).table x) L.key y) * a.density = (L.single U s n p x y).density := by
  have h := (hq.margin (L.point y) i).ne'
  dsimp only [Function.comp_apply] at h
  dsimp only [input,single]
  rw [fiber_mass,probe_mass,probe_density,funext (L.mass y),mul_inv_cancel_left₀ h,
    unitSeries,ite_eq_right h,← mul_assoc,← map_mul,mul_inv_cancel₀ h,map_one,one_mul]
  exact ⟨rfl,rfl⟩

theorem marked_eq (y : Y) :
    let a := T.input G P (test_graded U s n) hq hu (L.point y) i x
    WordJet.fiber ((W).table x) L.key y * a.numerator = (L.single U s n p x y).numerator ∧
    C (WordJet.fiber ((W).table x) L.key y) * a.marked = (L.single U s n p x y).marked := by
  have h := (hq.margin (L.point y) i).ne'
  dsimp only [Function.comp_apply] at h
  dsimp only [input,single,scale]
  rw [fiber_mass,probe_numerator,probe_marked,funext (L.signal y),mul_inv,
    ← mul_assoc,mul_inv_cancel_left₀ h,← mul_assoc,← map_mul,mul_inv_cancel_left₀ h]
  exact ⟨rfl,rfl⟩

theorem reference_eq (y : Y) :
    let a := T.input G P (test_graded U s n) hq hu (L.point y) i x
    a.reference = (L.referenceRead U s n p x).numerator ∧
    a.pair = (L.referenceRead U s n p x).marked := by
  have h := (hq.pair i).ne'
  dsimp only [Function.comp_apply] at h
  dsimp only [input,referenceRead]
  rw [probe_numerator,probe_marked,funext L.reference,unitSeries,ite_eq_right h]
  exact ⟨rfl,rfl⟩

end

def sensor (L : Lens T i Y) : WordJet.Sensor ((W).table x) i where
  Y := Y
  keys := univ
  key := L.key
  key_mem _ _ := mem_univ _
  input y := T.input G P (test_graded U s n) hq hu (L.point y) i x
  single := L.single U s n p x
  pair := L.referenceRead U s n p x
  reads o _ _ := L.read_eq U s n p x hq hu o
  marginal y _ _ := L.marginal_eq U s n p x hq hu y
  marked y _ _ := L.marked_eq U s n p x hq hu y
  reference y _ _ := L.reference_eq U s n p x hq hu y

end Lens
end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
