module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Sum

/-! Compare private and compressed rows by changing one active child at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Initial.Place (Invariant)
open Report (Step Active Mode)
open Placement (Layout)
open Local (letter multiply)
open Initial.Step (stage level mask)
open MvPowerSeries
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u v b γ Δ σ : ℝ} {n m : ℕ} {η : Wide}
    {P : Probes n F u} {Q : Probes n F v} {R : Family → Jet ℂ n}
    (S : Step F u Δ σ m A Θ) (H : Report.Region S.grading u v S.r b)
    (s : Active m S.r) (j : Fin s.val.card → Mode A)
local notation "I" => Fin s.val.card
local notation "E" => (A → Mass F u)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ}
    {M : ℕ} (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (y : (ι → ℝ) → Table.Map F.Tone) (U : Values n (A → Mass F u))

def colors (S : Report.Step F u Δ σ m A Θ) (U : Values n (A → Mass F u)) :
    Values n (Fin 2 → Mass F u) := fun j => Report.colors S.mark (U j)

def mode (d : ℕ) : Mode A → Values n (Mass F u)
  | .inl c => if d = 0 then letter (colors S U) c
      else apply (expand hn ψ (compress S.op c d ∘ y)) (colors S U)
  | .inr a => letter U a

def dataAt (w : Finset I) (i : I) :=
  mode S hn ψ y U (level S s j w i) (j i)

def productAt (η : Wide) (w : Finset I) :=
  multiply n ((stageAt S H s j w).product η S.protect S.region.small)
    (dataAt S s j hn ψ y U w)

variable {hn ψ y} {r : Room F u η γ}
    (h : Chart η P R) (g : Chart η Q R) (hr : Invariant F R)
    (hb : 1 < b) (hs : Substitute hn ψ S.op y r P)
    (hu : ∀ j, Mark.Orbit.project (colors S U j) = colors S U j)

include h g hr hb hs hu

theorem adjacent (w : Finset I) (i : I) (hi : i ∉ w) :
    productAt S H s j hn ψ y U η w -
      productAt S H s j hn ψ y U η (Insert.insert i w) ∈ kernel Q := by
  have he (l : I) (hl : l ≠ i) :
      dataAt S s j hn ψ y U w l = dataAt S s j hn ψ y U (Insert.insert i w) l := by
    rw [dataAt,dataAt,Initial.Step.unchanged S s j w hl]
  by_cases hz : level S s j (Insert.insert i w) i = 0
  · have hv : dataAt S s j hn ψ y U w = dataAt S s j hn ψ y U (Insert.insert i w) := by
      funext l
      by_cases hl : l = i
      · subst l
        rw [dataAt,dataAt,hz,Initial.Step.inactive S s j hi]
      exact he l hl
    rw [productAt,productAt,stage_zero S H s j hi hz,hv,sub_self]
    exact (kernel Q).zero_mem
  obtain ⟨c,hc⟩ := Initial.Step.active_color S s j w hz
  refine hs.insert h g hr (stage_align S H s j hi) (stage_open S H s j hb hz)
    (colors S U) hu c he ?_ ?_
  · rw [dataAt,Initial.Step.inactive S s j hi,hc,mode,ite_eq_left rfl]
    rfl
  rw [dataAt,hc,mode,ite_eq_right hz]

theorem telescope :
    productAt S H s j hn ψ y U η ∅ - productAt S H s j hn ψ y U η univ ∈ kernel Q := by
  suffices ∀ w, productAt S H s j hn ψ y U η ∅ - productAt S H s j hn ψ y U η w ∈ kernel Q
    from this univ
  intro w
  induction w using Finset.induction_on with
  | empty => rw [sub_self]; exact (kernel Q).zero_mem
  | @insert i w hi ih =>
    have hh := adjacent S H s j U h g hr hb hs hu w i hi
    simpa only [sub_add_sub_cancel] using (kernel Q).add_mem ih hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
