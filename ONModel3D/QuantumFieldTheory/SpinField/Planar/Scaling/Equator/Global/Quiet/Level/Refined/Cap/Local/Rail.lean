module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! The three global gaps, corrected by the disk and belt costs,
are a sum of forms localized in the outer disk. Reversing all
inclusions supplies their counterpart in the inner complement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Mix (Together Admissible reading)
open Refined.Form (InteriorDomain exterior exterior_sum)
open Refined.Parity (Bounded Exact outside)
open Belt (gaps)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P Q R X Y Z : VonNeumannAlgebra H} {x y u v Ω : H}

def rail (P Q R : VonNeumannAlgebra H) (x Ω : H) :=
  exterior P Q x Ω + exterior Q R x Ω - exterior P R x Ω - ‖x‖^2*gaps Ω P Q R

theorem rail_eq (hx : ‖x‖ = 1)
    (hX : truncateRail Q P = X) (hY : truncateRail R Q = Y) (hZ : truncateRail R P = Z) :
    rail P Q R x Ω = gaps x P Q R - gaps Ω P Q R + 2*Corner.Mix.reading Q x Ω -
      Corner.Mix.reading X x Ω - Corner.Mix.reading Y x Ω + Corner.Mix.reading Z x Ω := by
  simp only [rail,exterior,Read.Mix.value,Read.Mix.direction_unit hx,hx,
    one_pow,one_mul,hX,hY,hZ,gaps]
  ring

theorem reversed (h : P ≤ Q) (k : Q ≤ R) (hx : ‖x‖ = 1) :
    gaps x R.commutant Q.commutant P.commutant = gaps x P Q R := by
  rw [gaps,gaps,VonNeumannAlgebra.commutant_commutant,VonNeumannAlgebra.commutant_commutant,
    mutual_swap hx (show Apart R.commutant Q from anti k),
    mutual_swap hx (show Apart Q.commutant P from anti h),
    mutual_swap hx (show Apart R.commutant P from anti (h.trans k)),add_comm]

theorem opposite (h : truncateRail Q P = X) :
    truncateRail P.commutant Q.commutant = X := by
  rw [← h,truncateRail_eq,truncateRail_eq,VonNeumannAlgebra.commutant_commutant,join_comm]

structure Ladder (P Q R : VonNeumannAlgebra H) (Ω : H) : Prop where
  first : P ≤ Q
  last : Q ≤ R
  core : Approximable P
  disk : Approximable Q
  hull : Approximable R
  beyond : Cyclic R.commutant Ω
  inner : Cyclic (truncateRail Q P) Ω
  outer : Cyclic (truncateRail R Q) Ω

structure Ready (P Q R : VonNeumannAlgebra H) (x Ω : H) : Prop where
  inner : InteriorDomain P Q x Ω
  outer : InteriorDomain Q R x Ω
  full : InteriorDomain P R x Ω

theorem Ladder.sum [TopologicalSpace.SeparableSpace H] (h : Ladder P Q R Ω)
    (w : Vacuum Ω) (e : Together R x y u v) (a : Ready P Q R x Ω)
    (b : Ready P Q R y Ω) (c : Ready P Q R u Ω) (d : Ready P Q R v Ω) :
    rail P Q R x Ω + rail P Q R y Ω = rail P Q R u Ω + rail P Q R v Ω := by
  have h₁ := exterior_sum h.core h.disk h.first (h.beyond.mono (anti h.last))
    h.inner (e.mono h.last) w a.inner b.inner c.inner d.inner
  have h₂ := exterior_sum h.disk h.hull h.last h.beyond
    h.outer e w a.outer b.outer c.outer d.outer
  have hl : truncateRail Q P ≤ truncateRail R P :=
    le_meet.mpr ⟨(truncateRail_le ..).trans h.last,(le_meet.mp le_rfl).2⟩
  have h₃ := exterior_sum h.core h.hull (h.first.trans h.last) h.beyond
    (h.inner.mono hl) e w a.full b.full c.full d.full
  unfold rail
  linarith only [h₁,h₂,h₃,congrArg (fun t => t*gaps Ω P Q R) (Form.mass e)]

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A B : Finset ι}
    {M : Finset ι → VonNeumannAlgebra H}

theorem exact_rail (m : Parity.Bounded M Ω) (h : Exact M Bᶜ) (d : Exact M (B \ A)ᶜ) :
    truncateRail (M B) (M A) = M (B \ A) := by
  have he : (M B).commutant = join (outside M) (M Bᶜ) := by
    rw [← h.dual,compl_compl]
  have ht : Bᶜ ∪ A = (B \ A)ᶜ := by
    ext i
    simp only [mem_union,mem_compl,mem_sdiff]
    tauto
  rw [truncateRail_eq,he,join_assoc,← m.union,ht]
  rw [Exact,UniqueCFT.Entropy.PulseWord.Algebra.cap,compl_compl] at d
  exact d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
end
