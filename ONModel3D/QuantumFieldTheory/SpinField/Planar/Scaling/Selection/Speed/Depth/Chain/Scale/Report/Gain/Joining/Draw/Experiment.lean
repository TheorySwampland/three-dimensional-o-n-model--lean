module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Deep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Sample

/-! Sequential disclosure on a positive finite probability space.
A restricted observation may replace the full history if it
leaves the same set of attainable next symbols. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter
open UniqueCFT.Report (Law)
open Trace (mass conditional joint)
open scoped Classical

structure Experiment (Ω B A I : Type) (n : ℕ) where
  start : Ω → B
  mark : Fin n → Ω → A
  short : Fin n → Ω → I

namespace Experiment

variable {Ω B A I : Type} {n : ℕ} (P : Experiment Ω B A I n)

abbrev Key (B A : Type) (n : ℕ) := B × (Fin n → Option A)

def key (i : ℕ) (x : Ω) : Key B A n :=
  (P.start x,fun j => if j.val < i then some (P.mark j x) else none)

def full (j : Fin n) (x : Ω) := (P.key j x,P.short j x)

theorem key_eq {i : ℕ} {x z : Ω} :
    P.key i x = P.key i z ↔
      P.start x = P.start z ∧ ∀ j : Fin n, j.val < i → P.mark j x = P.mark j z := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h,fun j hj => ?_⟩
    have he := congrFun (congrArg Prod.snd h) j
    simpa only [key,ite_eq_left hj,Option.some.injEq] using he
  rintro ⟨h,g⟩
  refine Prod.ext h (funext fun j => ?_)
  by_cases hj : j.val < i
  · simp only [key,ite_eq_left hj,g j hj]
  simp only [key,ite_eq_right hj]

theorem key_mono {i j : ℕ} {x z : Ω} (h : P.key i x = P.key i z) (hj : j ≤ i) :
    P.key j x = P.key j z := by
  obtain ⟨h,g⟩ := P.key_eq.mp h
  exact P.key_eq.mpr ⟨h,fun a ha => g a (ha.trans_le hj)⟩

theorem key_succ {j : Fin n} {x z : Ω} :
    P.key (j.val+1) x = P.key (j.val+1) z ↔
      P.key j.val x = P.key j.val z ∧ P.mark j x = P.mark j z := by
  refine ⟨fun h => ⟨P.key_mono h (Nat.le_succ _),(P.key_eq.mp h).2 j (Nat.lt_succ_self _)⟩,?_⟩
  rintro ⟨h,he⟩
  obtain ⟨h,g⟩ := P.key_eq.mp h
  refine P.key_eq.mpr ⟨h,fun k hk => ?_⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl|hl
  · exact g k hl
  rw [show k = j from Fin.ext hl]
  exact he

structure Regular : Prop where
  restrict : ∀ (j : Fin n) x z, P.key j.val x = P.key j.val z → P.short j x = P.short j z
  attain : ∀ j x z, P.short j x = P.short j z →
    ∃ w, P.key j.val w = P.key j.val x ∧ P.mark j w = P.mark j z
  finish : Function.Injective (P.key n)

def Known (i : ℕ) (f : Ω → ℝ) : Prop := ∀ x z, P.key i x = P.key i z → f x = f z

variable {P} {j : Fin n} {x z : Ω}

theorem Regular.full_eq (h : P.Regular) :
    P.full j x = P.full j z ↔ P.key j.val x = P.key j.val z :=
  ⟨congrArg Prod.fst,fun h' => Prod.ext h' (h.restrict j x z h')⟩

theorem Regular.next (h : P.Regular) :
    joint (P.full j) (P.mark j) x = joint (P.full j) (P.mark j) z ↔
      P.key (j.val+1) x = P.key (j.val+1) z := by
  rw [P.key_succ,← h.full_eq]
  exact ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,fun e => Prod.ext e.1 e.2⟩

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
