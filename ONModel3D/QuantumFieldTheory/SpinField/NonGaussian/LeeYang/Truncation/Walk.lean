module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Circle

/-! Multiply the one-insertion estimates along a finite list of directions. At each nonreal point all intermediate denominators are nonzero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

def Control (p q : ℝ[X]) (k : ℕ) : Prop :=
  ∀ z : ℂ, z.im ≠ 0 → 1 ≤ ‖z‖ →
    |z.im|^k * ‖read q z / read p z‖ ≤ (7*‖z‖^2)^k * ‖read q I / read p I‖

theorem Control.scale (h : Control p q k) (a : ℝ) (ha : a ≠ 0) :
    Control (C a * p) (C a * q) k := by
  unfold Control read at *
  simpa only [map_mul,aeval_C,Complex.coe_algebraMap,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ha)] using h

theorem Control.step (h : Control p q k) (hs : q.Splits) (hq : q ≠ 0) (hu : Resolves q u) :
    Control p u (k+1) := by
  intro z hz hr
  have he (w : ℂ) (hw : w.im ≠ 0) :
      ‖read u w / read p w‖ = ‖read u w / read q w‖ * ‖read q w / read p w‖ := by
    rw [← norm_mul,div_mul_div_cancel₀ (nonreal hs hq hw)]
  rw [he z hz,he I (by simp),pow_succ',pow_succ',mul_mul_mul_comm,
    mul_mul_mul_comm (7*‖z‖^2)]
  exact mul_le_mul (quotient hs hq hu hz hr) (h z hz hr) (by positivity) (by positivity)

open MvPolynomial (affineLineRestriction)
variable {J : Type*} [Fintype J] {N : ℕ+} {i : Fin N}
  {P : MvPolynomial (Axis J N) ℝ} {e w x : Axis J N → ℝ}

def applyList : List (Axis J N → ℝ) → MvPolynomial (Axis J N) ℝ → MvPolynomial (Axis J N) ℝ
  | [], P => P
  | w :: l, P => dir w (applyList l P)

theorem StableAt.walk (h : StableAt i d P) (he : e ∈ future J i)
    (x : Axis J N → ℝ) {l : List (Axis J N → ℝ)}
    (hl : ∀ w ∈ l, w ∈ future J i) (hd : l.length ≤ d) :
    StableAt i (d-l.length) (applyList l P) ∧
      Control (affineLineRestriction x e P) (affineLineRestriction x e (applyList l P)) l.length := by
  induction l with
  | nil =>
    refine ⟨h,fun z hz _ => ?_⟩
    have hn := line_ne_zero h.1 (h.2 _ he) x
    have hs := (h.2 _ he).2 x
    rw [applyList,div_self (nonreal hs hn hz),div_self (nonreal hs hn (z := I) (by simp))]
    simp
  | cons a l ih =>
    rw [List.length_cons] at hd
    obtain ⟨hu,hc⟩ := ih (fun w hw => hl w (List.mem_cons_of_mem a hw)) (by omega)
    have ht : 0 < d-l.length := by omega
    have ha := hl a (List.mem_cons_self ..)
    have hv := hu.2 e he
    rw [applyList,List.length_cons,Nat.sub_add_eq]
    exact ⟨hu.insert ht ha,hc.step (hv.2 x) (line_ne_zero hu.1 hv x) (hu.resolves ht he ha x)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
