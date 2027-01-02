module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Precision

/-! Read the estimates on the original atoms. A distant charge leaves the joint term alone. A single nearby charge restores the raw mark in both measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Finset PowerSeries WordJet TreeJet Reference
open Fold.Density.Still (gate)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index shell thickness)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {m j k s g B D n : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {S : Finset Site} {c : Site} {E H τ : ℝ}
    {U : ℤ → Reference.Expansion ℕ A X} {v : Letters A}
local notation "Y₀" => shell m g (thickness 4 j)
variable (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (he : ∀ T, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := T) = Meet.Mixing.mean v T)
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S) (mark : Fin 2 → A → ℝ) (x y : X)
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction)

local notation "Q₀" => TreeJet.table hb S x
local notation "M₀" => signal h mark U s j x
local notation "Z₀" => Relay.center Q₀ (V x y ∘ crop hv)
local notation "R₀" => exp (E*j)^2
local notation "G₀" => Profile.test U s (-(j:ℤ))
local notation "T₀" => Survey.panel K Y₀ mark p

variable (hp : Measured K g mark v U s j k x p H)
    (hQ : Condition.Rule (TreeJet.table hb S x) K B j k (exp (E*j)^2))
    (hB : TreeJet.Layout.budget m 1 ≤ B) (hs : S ⊆ box (Probe.size B j))
    (hE : Precision H τ n k D j E) (hz : Condition.Strong (TreeJet.table hb S x) k (exp (E*j)^2)
      (Relay.center (TreeJet.table hb S x) (V x y ∘ crop hv)))

include hp hc he hE hz

omit [Nonempty A] in
theorem controls :
    Condition.Controls Q₀ (gate h) M₀ Z₀ k R₀ :=
  ⟨hp.single hb mark x h hE.single,
    fun i => hp.projected hb hc mark x h he hE.single (univ.erase i),hz⟩

include h hQ hB hs

set_option maxHeartbeats 2000000 in
theorem outside (hd : ∀ i : Index p, distant g c (p.get i)) :
    Outside K Y₀ mark p U s j V x y c k D := by
  have ht := controls hb hc he h mark x y hv V hp hE hz
  have hr := distant_response hp.1 h mark x hv (V x y) hQ hB hs ht hd
  unfold Outside
  dsimp only
  erw [projected_response hb hc h mark x hv V y,ambient_joint hb hc x h hv V y mark,
    projected_product hb hc h mark x univ]
  exact hr.trans hE.total

set_option maxHeartbeats 2000000 in
theorem uncut (hj : 4 ≤ j) (i : Index p) (hi : ¬ distant g c (p.get i)) :
    let O := report (Density.Still.channel h)
      (fun o => ∏ b ∈ univ.erase i, (T₀).leg G₀ o b x)
    testNorm k 1 ((T₀).series G₀ x - (Q₀).law (O * M₀ i)) ≤ exp (-(D:ℝ)*j) ∧
    testNorm k 1 (magnetic T₀ U s j V x y c - (Q₀).law (O * (M₀ i * Z₀))) ≤
      exp (-((D:ℝ)+1)*j) := by
  have ht := controls hb hc he h mark x y hv V hp hE hz
  obtain ⟨hp',hz'⟩ := close_response hp.1 h mark x hv (V x y) hQ hB hs ht hj i hi
  dsimp only
  rw [projected_series hb hc h mark x,projected_response hb hc h mark x hv V y,
    projected_product hb hc h mark x]
  exact ⟨hp'.trans hE.error,hz'.trans hE.small⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
