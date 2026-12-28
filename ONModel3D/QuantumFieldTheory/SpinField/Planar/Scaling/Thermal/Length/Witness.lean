module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit

/-! Choose finite witnesses and a single limiting thermal law on the
same scales. The temperature approaches the threshold even when the
terminal radii occupy a nonvanishing fraction of the mass window. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness

open Critical Filter NonGaussian.Budget
open NonGaussian (betaChi)
open Newton.Contact (Roots)
open scoped Topology

variable {L : ℕ} {D : ℝ} {P : FieldLaw 2}

/-- Each witness radius is also a peak of the susceptibility divided
by radius. The comparison factor for its past is fixed for the full
sequence of finite graphs. -/
structure Sequence (D : ℝ) (L : ℕ) (P : FieldLaw 2) where
  C : ℝ
  a : ℕ → ℝ
  b : ℕ → Band
  u : ℕ → ℕ
  pos : 0 < C
  grows : Tendsto a atTop atTop
  radius : Tendsto u atTop atTop
  mass : ∀ n, (2:ℝ)^(u n) * m (b n) ≤ D
  peaks : ∀ n, AtPeak (b n) (a n) C L (u n)
  law : HasFieldLimit atTop (fun n => row (b n) (u n)) P

theorem Sequence.inWindow (s : Sequence D L P) : InWindow D P :=
  ⟨s.b,s.u,s.radius,s.mass,s.law⟩

theorem Sequence.quotient (s : Sequence D L P) (hL : 4 ≤ L) :
    Tendsto (fun n => Weak.quotient (s.b n) (2^s.u n)) atTop atTop :=
  large_quotient hL s.grows s.peaks

theorem Sequence.temperature (s : Sequence D L P) :
    Tendsto (fun n => (s.b n : ℝ)) atTop (𝓝[≤] betaChi) := by
  refine tendsto_betaChi (D := D) (u := fun n => 2^s.u n)
    (fun n => in_band (s.b n).property)
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp s.radius) ?_
  intro n
  simpa only [Nat.cast_pow,Nat.cast_two] using s.mass n

theorem Sequence.negative (s : Sequence D L P) (hg : WindowGap D) :
    NonGaussian.fourthCumulant P first (fun _ => plateau) < 0 := by
  obtain ⟨_,hp,h⟩ := hg.deficit
  exact neg_pos.mp (hp.trans_le (h _ s.inWindow))

theorem sequence (h : ¬ ∃ K > (0:ℝ), Roots D K L) (hL : 4 ≤ L) :
    ∃ P, Nonempty (Sequence D L P) := by
  obtain ⟨C,hC,hc⟩ := choose h hL
  obtain ⟨B,hB⟩ := eventually_atTop.mp hc
  let a (n : ℕ) := B + n
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_left _ B tendsto_natCast_atTop_atTop
  choose b u hw hp using fun n : ℕ => hB (a n) (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hu := large_scale hL ha hp
  obtain ⟨k,P,hk,hP⟩ := extract b u
  exact ⟨P,⟨⟨C,a ∘ k,b ∘ k,u ∘ k,hC,ha.comp hk.tendsto_atTop,
    hu.comp hk.tendsto_atTop,fun n => hw (k n),fun n => hp (k n),hP⟩⟩⟩

theorem roots_of_exclusion (hL : 4 ≤ L) (hg : WindowGap D)
    (he : ∀ P, Sequence D L P →
      NonGaussian.fourthCumulant P first (fun _ => plateau) < 0 → False) :
    ∃ K > (0:ℝ), Roots D K L := by
  by_contra h
  obtain ⟨P,⟨s⟩⟩ := sequence h hL
  exact he P s (s.negative hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness
