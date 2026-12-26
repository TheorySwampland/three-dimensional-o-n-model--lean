module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed.Bound

/-! Every retained endpoint remains active under the common history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed

open Finset

open MeasureTheory

open Cumulant (initial Reach Near State cost Family Dress value branch)
open Cumulant.Model (Param Input)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {ι 𝒰 : Type} [Fintype ι] [DecidableEq ι] {P : Param} {T : Track ι 𝒰}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {hm : ∀ z, MeasurePreserving (Cumulant.Model.move z) ν.toMeasure ν.toMeasure}
  {D : Finset (Finset (Option ι))} {β C : ℝ}

open Cumulant.Count (Crosses)
open Finish (active mem_active)

theorem Track.Setup.stay (h : T.Setup P) (hD : Family D)
    (hc : ∀ a, ∃ B ∈ D, some a ∈ B) {t : ℕ} {s : State ι}
    (hs : Reach (Cumulant.Model.frame P T.y ∅) 0 P.J (Cumulant.initial D) t s) :
    T.H.map .some ⊆ active s.blocks := by
  intro l hl
  obtain ⟨a,ha,rfl⟩ := mem_map.1 hl
  let p : Option ι → Prop := (· = some a)
  have hz : ∃ B ∈ D, Crosses p B := by
    obtain ⟨B,hB,hab⟩ := hc a
    have ht := hD.two B hB
    have he := card_erase_add_one hab
    obtain ⟨k,hk⟩ := card_pos.1 (show 0 < #(B.erase (some a)) by omega)
    exact ⟨B,hB,⟨_,hab,rfl⟩,k,(mem_erase.1 hk).2,(mem_erase.1 hk).1⟩
  have hv : ∃ B ∈ s.blocks, Crosses p B := by
    induction hs with
    | start => exact hz
    | next _ _ _ ih => exact ih
    | @step t s s' _ ht hstep ih =>
      refine Crosses.step hstep ?_ ih
      intro f g hfg
      have hlevel : t+1 ∈ Icc 1 P.J := mem_Icc.2 ⟨Nat.succ_pos _, ht⟩
      simp only [p, Option.some.injEq]
      constructor
      · rintro rfl
        exact by_contra fun he => h.separate _ hlevel _ ha _ (Ne.symm he) hfg
      · rintro rfl
        exact by_contra fun he => not_near_symm (h.separate _ hlevel _ ha _ (Ne.symm he)) hfg
  obtain ⟨B,hB,⟨k,hk,he⟩,_⟩ := hv
  rw [mem_active]
  refine ⟨B,hB,?_⟩
  change some a ∈ B
  rw [← show k = some a from he]
  exact hk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed
end
