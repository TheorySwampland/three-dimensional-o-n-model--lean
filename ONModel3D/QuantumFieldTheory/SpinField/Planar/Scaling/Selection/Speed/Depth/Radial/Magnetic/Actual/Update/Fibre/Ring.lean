module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Restore
import Mathlib.Tactic.Positivity

/-! Match two posterior readings across a deleted annulus. The inner
tilt is common on the smaller record, while the two outer tilts need
not agree. Recover the uncut responses by finite differences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset UniqueCFT.Report
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Reading.Orbit.Insertion (Degree)
open Recovery.Letter (Word)
open scoped Classical

variable {X Z : Type} [Fintype X] {m n N s d k : ℕ} {b : X → Z} {P : Precision}
    {p : Law (Word X N)} {q : Law (Word X s)} {u : Word X N → Word X s}
    {g : Word X s → ℝ}

def Split (P : Precision) (b : X → Z) (u : Word X N → Word X s)
    (p : Law (Word X N)) (q : Law (Word X s)) (d k : ℕ)
    (g : Word X s → ℝ) (E : Word X N → ℝ) (F : Word X s → ℝ) : Prop :=
  ∃ (m n : ℕ) (h : box n ⊆ box N) (h' : box n ⊆ box s)
    (a : Word X s → ℝ) (B : Word X N → ℝ) (C : Word X s → ℝ),
    Shield p b m h (P.E^(2^d*k)) ∧ Shield q b m h' (P.E^k) ∧
    Sees (terminal b ∘ u) (innerOutput b h) ∧
    E = a ∘ u + B ∧ F = a + C ∧
    (∀ x, |a x| ≤ P.H^6) ∧ (∀ x, |B x| ≤ P.H^6) ∧ (∀ x, |C x| ≤ P.H^6) ∧
    ReadsOn (fun i : ↥(box N) => i.val ∈ box m) (a ∘ u) ∧
    ReadsOn (fun i : ↥(box s) => i.val ∈ box m) a ∧
    ReadsOn (fun i : ↥(box N) => i.val ∈ box m) (g ∘ u) ∧
    ReadsOn (fun i : ↥(box s) => i.val ∈ box m) g ∧
    Exterior b n B ∧ Exterior b n C

theorem Budget.split (h : Budget P d) (hk : 0 < k)
    (hu : Image p q u) (ht : Sees (terminal b) (terminal b ∘ u)) (hg : ∀ y, |g y| ≤ P.H^6)
    {E : Word X N → ℝ} {F : Word X s → ℝ} (he : Split P b u p q d k g E F) :
    Moment p k (P.err (exponent d+2))
      (fun x => response p (terminal b) d E (g ∘ u) x - response q (terminal b) d F g (u x)) := by
  obtain ⟨m,n,hn,hn',a,B,C,hp,hq,hi,rfl,rfl,ha,hB,hC,ha₁,ha₂,hg₁,hg₂,hb,hc⟩ := he
  have hε := pow_le_pow_of_le_one P.positive.le P.small
    (show k ≤ 2^d*k by exact Nat.le_mul_of_pos_left _ (by positivity))
  have h₁ := h.outer hk hp hε (fun x => ha (u x)) ha₁ hB hb (fun x => hg (u x)) hg₁
  have h₂ := h.inner hk hp le_rfl hu ht hi ha ha₁ hg hg₁
  have h₃ := h.outer hk hq le_rfl ha ha₂ hC hc hg hg₂
  have h₄ := (hu.moment _).mpr h₃.reverse
  exact (h₁.chain h₂ hk).chain h₄ hk |>.relax (by omega)

theorem Budget.ring (h : Budget P d) (hk : 0 < k)
    (hu : Image p q u) (ht : Sees (terminal b) (terminal b ∘ u)) (hg : ∀ y, |g y| ≤ P.H^6)
    {E : Finset (Fin (d+1)) → Word X N → ℝ} {F : Finset (Fin (d+1)) → Word X s → ℝ}
    (hE : Degree 1 E) (hF : Degree 1 F)
    (hs : ∀ R : Finset (Fin (d+1)), R.Nonempty → Split P b u p q d k g (E R) (F R)) :
    Moment p k (P.err (exponent d+3))
      (fun x => response p (terminal b) d (E ∅) (g ∘ u) x - response q (terminal b) d (F ∅) g (u x)) := by
  have h₁ := response_degree p (terminal b) hE (g ∘ u) d
  have h₂ := (response_degree q (terminal b) hF g d).map (fun f => f ∘ u) (fun _ _ => rfl)
  have he := restore (p := p) (h₁.sub h₂) (S := univ) (by simp) hk (P.err_nonneg (exponent d+2))
    (fun R _ hR => h.split hk hu ht hg (hs R hR))
  refine he.mono ?_
  rw [card_univ,Fintype.card_fin,← P.err_next (exponent d+2)]
  exact mul_le_mul_of_nonneg_right h.recovery (P.err_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
