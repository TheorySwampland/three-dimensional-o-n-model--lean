module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Pinned.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Finite.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Late

/-! Recover a bounded set of point values selected after fixing both the word and the insertion site. All other legs use their original simultaneous charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Pinned

open Critical Filter Finset Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index shell thickness)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X} {K : Channel (width m) A}
    {p : List Signal.Mark} {mark : Fin 2 → A → ℝ}
local notation "Y₀" => shell m g (thickness 4 j)

open Meet (depth window)
open Magnetic.Word.Geometry (Ready)
open Relay.Positive (Range)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {κ : Type} {F : Flow.Frame κ} {b : Book κ}
    {l : Filter ℕ} {w P : ℕ → ℝ} {N : ℕ → ℕ} {q : ℕ → ℤ → Letters A}
    {α C J : ℝ} {hbase : ∀ s n, Baseline U s n}

variable {G : ℝ}

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 4096 in
theorem result (hw : Meet.PositiveScale l w) (hr : Meet.Weight.Room l w P N)
    (hco : ∀ s n, Consistent U s n)
    (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = Meet.Mixing.mean (q s n) S)
    (hC : 1 ≤ C) (hJ : 1 ≤ J) (hG : 1 ≤ G)
    (hm : Rates l N P F b K g mark q U α C G)
    (hp : Density.Unchanged.Priced K g mark q U l F b P N α C J)
    (hf : Finite.Window l N U K g mark hbase)
    (ho : Recovery l w U K g mark F b α hbase) :
    Recovery_with l w U K g mark F b α hbase := by
  intro B σ hσ
  filter_upwards [Meet.Weight.valid hC hw B,ho B σ hσ,eventually_ge_atTop 1]
    with D hd hD hd₀ k L M A₀ hL H
  obtain ⟨d₁,h₁⟩ := hm k
  obtain ⟨d₂,h₂⟩ := hp k 576 (by decide) 1 one_pos
  obtain ⟨d₃,h₃⟩ := hf k A₀ (M+1) L (cost J G H)
  have ht := Whitney.Read.depth_top hw hd₀
  filter_upwards [hd,hr.graphs B,hr.interior D,hD k L (M+1) hL H,h₁,h₂,h₃,
    ht.eventually_ge_atTop d₁,ht.eventually_ge_atTop d₂,ht.eventually_ge_atTop d₃]
    with s hs hg htop hw' h₁ h₂ h₃ hd₁ hd₂ hd₃ j t ht x hx u hu p S hb Q h c hd r hz O ho T hT Y hy
  have hj := mem_Icc.mpr ⟨hs _ ht,htop⟩
  have hm₀ := h₁ t (ht.trans hg) j hj hd₁ x hx u hu
  obtain ⟨hpos,hcovered⟩ := h₂ t (ht.trans hg) j hj hd₂ x hx u hu
  have hlen : (p.length:ℝ) ≤ 1*j := by
    rw [one_mul]; exact Nat.cast_le.mpr hm₀.1.parcel.count
  have hsub := subwords hb x (he s _) h hJ hlen hpos hcovered
  have hf₀ := h₃ j (mem_Icc.mpr ⟨hd₃,htop⟩) x hx j le_rfl (by omega) p hm₀.1 h
    (lifted (H := H) x hJ hm₀.2.1) c
  have hx₀ := hw' t ht x hx u hu h c hd r hz O ho Y hy
  have hx₁ := compare hm₀.1 h hb x (hco s _) (zero_le_one.trans hG) hm₀.2.1 hsub
    hz hT hf₀ Y hy
  rw [Nat.cast_add,Nat.cast_one] at hx₀ hx₁
  exact Density.Replacement.join (by have := hm₀.1.large'; omega) hx₀ hx₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Pinned
end
