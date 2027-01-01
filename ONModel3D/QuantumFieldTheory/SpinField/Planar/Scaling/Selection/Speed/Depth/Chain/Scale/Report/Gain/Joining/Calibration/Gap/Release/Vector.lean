module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Moving.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Step.Mixture

/-! Match the exact moving letter vectors against all remote
families, before inserting them into any of the layouts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release

open Filter Network Network.Flow Finset
open Slot (Mass Room pairing)
open Letter.Period.Magnetic
open Initial.Step (raw raw_color raw_letter)
open Report (Step colors)
open Network.Eliminate (low)
open scoped Topology Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {n : ℕ}
    {u γ Δ p d σ : ℝ} {η : Wide} {o : F.Tables} {h : Room F u η γ}
local notation "W" => Mass F u

theorem Same.smul {x y : W} (he : Same h o n x y) (a : ℝ) : Same h o n (a • x) (a • y) := by
  intro O hO
  rw [map_smul,map_smul,map_smul,he _ hO]

def Colors (h : Room F u η γ) (o : F.Tables) (S : Step F u Δ σ n A Θ)
    (v : Table.Map F.Tone) (U : A → W) :=
  ∀ a : ℕ, a ≠ 0 → ∀ i : Fin 2, Same h o a (S.combined v U a (.inl i)) (colors S.mark U i)

theorem zero (S : Step F u Δ σ n A Θ) (v : Table.Map F.Tone) (U : A → W)
    (j : Report.Mode A) : S.combined v U 0 j = raw S.mark U j := by
  cases j with
  | inl c => rw [S.combined_zero,raw_color]
  | inr a => rw [S.combined_letter,raw_letter]

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    [FiniteDimensional ℝ (low Q Δ p)] (X : High.Supply κ Q Δ p d u η) {k : ℕ}

theorem colors_along (hd : 3 ≤ d) (g : High.Supply.Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3)
    (s : Spectrum Q Δ) :
    ∀ᶠ v in 𝓝 X.base, ∀ t : High.Interpret.Stamp X.h X.m.a X.o v, X.Magnetic σ k v t →
      ∀ (S : Step X.F u Δ σ n A Θ), S.op = X.replacement g s k →
      ∀ U, Mark.Orbit.project (colors S.mark U) = colors S.mark U →
      Colors X.h (X.F.put X.o η.width v) S v U := by
  filter_upwards [X.replaces (k := k) hd g ht s] with v hv t hm S hs U hU a ha c O hO
  let o' := X.F.put X.o η.width v
  have he : pairing X.h.fit.one X.h.upper η O o' (X.F.slice o' η.width) = X.viewNew v O := by
    apply ContinuousLinearMap.ext
    intro y
    have ht : Initial.Tested (pairing X.h.fit.one X.h.upper η O o' (X.F.slice o' η.width)) :=
      ⟨_,fun _ => rfl⟩
    have ht' : Initial.Tested (X.viewNew v O) := ⟨_,fun _ => rfl⟩
    refine congrFun (ht.ext_point η ht' fun w => ?_) y
    rw [High.Supply.viewNew,Slot.pairing_point,Slot.pairing_point,X.F.put_slice]
  rw [he,S.combined_color _ _ ha,hs]
  exact hv t hm O hO _ hU c a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release
end
