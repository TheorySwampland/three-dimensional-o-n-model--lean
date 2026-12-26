module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor.Auxiliary

/-! The signed estimate has the same two physical side factors as the unsigned one, up to a small power of the counting parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor

open Finset

open QFTInfra.LatticeMaximalCorrelation (Normal)
open Cumulant.Model (IsFace)
open Merge (Strip Region Offset shares)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {n : Normal} {x : κ → Site} {r : ℕ} {f : κ → ι → Fin 3}

open Mirror.Insert (Rule)
open Sheet (Motion)
open Signed (Track)
open Touch (Choice)

variable {α : Type} [DecidableEq ι] [DecidableEq α]
  {R : Rule ι α} {M : Motion R} {hit : ι → Finset κ} {T : Track κ (Choice R)}
  {L U : ι → ℤ} {i : ι} {j k : κ}

open MeasureTheory
open Cumulant (Family)
open Cumulant.Count (fullPrice)
open Price (factor)
open Price renaming coarse → cutTo
variable {D : Finset (Finset (Option κ))} {p : ℤ} {m W : ℝ} {J : ℕ}

omit [DecidableEq α] in
theorem wide (hc : Fee.Compatible T m W J)
    (hD : Family D) (hn : ∀ B ∈ D, none ∉ B)
    (hf : ∀ B ∈ D, ∃ k ∈ T.H, some k ∈ B) :
    Merge.Wide m J T.y D := by
  intro hJ B hB
  obtain ⟨k,hk,hkB⟩ := hf B hB
  have h₂ := hD.two B hB
  have h₁ := card_erase_add_one hkB
  obtain ⟨l,hl⟩ := card_pos.1 (show 0 < #(B.erase (some k)) by omega)
  obtain ⟨hne,h₃⟩ := mem_erase.1 hl
  cases l with
  | none => exact (hn B hB h₃).elim
  | some l =>
    have hv := hc.far k hk l (fun he => hne (congrArg some he.symm)) hJ
    unfold Cumulant.Near at hv
    push Not at hv
    obtain ⟨c, hc⟩ := hv
    rw [Int.cast_sub] at hc
    exact ⟨k,l,c,hkB,h₃,hc⟩

theorem Route.side (h : Route M hit T n L U r) (p : ℤ) (hW : 1 ≤ W) :
    fullPrice W (auxiliary T hit n L p W).y ≤
      fullPrice W (fun k : ↥(front T p) => T.x T.origin k) *
      fullPrice W (fun k : ↥((front T p)ᶜ) => T.x T.origin k) :=
  Price.sides_offset (h.offset p W T.origin) hW
    fun _ _ hh => ((h.shares_iff T.origin).1 hh).2

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {a b : Fin N}
  {Y B : ℝ} {l d : ℕ}

theorem fee_factors (h : Route M hit T n L U r) (hW : 1 ≤ W) (p : ℤ)
    (C : Finset κ) (hY : 0 ≤ Y) (hq : 0 ≤ B) :
    (l:ℝ)^(3493*Fintype.card κ) * Y^Fintype.card κ * fullPrice W (auxiliary T hit n L p W).y * B ≤
      ((l:ℝ)^(5*Fintype.card κ) * B) *
        (factor a b ν l W Y (cutTo C (front T p)) (fun k => T.x T.origin k) *
          factor a b ν l W Y (cutTo C (front T p)ᶜ) (fun k => T.x T.origin k)) := by
  have hs := h.side p hW
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hq).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Price.factor_both hY _ _ _) (by positivity))
  rw [show 3493*Fintype.card κ = 5*Fintype.card κ + 3488*Fintype.card κ by ring, pow_add]
  ring

theorem point [Zero α] (hI : Fee.Input a b ν l J W Y)
    (h : Route M hit T n L U ⌊W/(l:ℝ)^20⌋₊) (hW : 1 ≤ W) (hY : 0 ≤ Y)
    (hj : Merge.Levels ((l:ℝ)^20) W J)
    (hp : ∀ z k, p + ⌊W/(l:ℝ)^20⌋₊ ≤ T.x z k 0 ∨ T.x z k 0 ≤ p - ⌊W/(l:ℝ)^20⌋₊)
    (ho : OpenPair T hit ((l:ℝ)^20) J) (hw : ∀ z, T.weight z = ∏ i, R.weight i (z.val i))
    (hs : Source.Steep ν n)
    (hD : Family D) (hn : ∀ B ∈ D, none ∉ B) (hf : ∀ B ∈ D, ∃ k ∈ T.H, some k ∈ B)
    (hc : ∀ k, ∃ B ∈ D, some k ∈ B) (hl : ∑ B ∈ D, #B ≤ Fintype.card κ)
    (hm : 1 ≤ Fintype.card κ) (hd : 2*Fintype.card κ ≤ d) (hd' : d ≤ l)
    (hb : (∑ z, |T.weight z|) ≤ B) (C : Finset κ) :
    |T.initial a b ν D| ≤
      ((l:ℝ)^(5*Fintype.card κ) * Fee.gain l d B (Insert.price R univ)) *
        (factor a b ν l W Y (cutTo C (front T p)) (fun k => T.x T.origin k) *
          factor a b ν l W Y (cutTo C (front T p)ᶜ) (fun k => T.x T.origin k)) := by
  have hcomp := h.compatible hW hj hp ho
  have he := hI ι κ α R M (auxiliary T hit n L p W) hit n L U
    (h.aux_space p W) (h.aux_link p W) hw hs hcomp D hD hn hc hl
    (wide hcomp hD hn hf) d hm hd hd' B hb
  exact he.trans (fee_factors h hW p C hY (Fee.gain_nonneg l d
    (le_trans (sum_nonneg fun _ _ => abs_nonneg _) hb) (Insert.price_nonneg R univ)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor
end
