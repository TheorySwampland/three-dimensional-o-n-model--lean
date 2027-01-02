module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Window
import Mathlib.Tactic.Positivity

/-! One comparison holds uniformly over all guarded outputs supplied by the middle relay, including the constant test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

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

variable [Nonempty A] {H : ℝ}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem recovered (hw : Meet.PositiveScale l w) (hr : Meet.Weight.Room l w P N)
    (hm : F.period = (width m:ℝ)) (hb : b.unit.val ≤ 1)
    (hi : Meet.Mixing.Interior K)
    (hC : 1 ≤ C) (h : Rates l N P F b K g mark q U α C H)
    (hstrip : Strip.Estimates l N K U) (hwide : Survey.Broad l N U)
    (hbase : ∀ s n, Baseline U s n) (hco : ∀ s n, Consistent U s n)
    (he : ∀ s n T, Profile.base ∘ Profile.test U s n (S := T) = Meet.Mixing.mean (q s n) T) :
    Recovery l w U K g mark F b α hbase := by
  intro B σ hσ
  have hβ := Nat.one_lt_cast.mp (F.period_gt.trans_eq hm)
  filter_upwards [Meet.Weight.valid hC hw B,ranges (K := K) (g := g) (ε := α)
    hw hm hb B hσ,eventually_ge_atTop 1] with D hd he' hD k L M hL Z
  let B₀ := Density.Replacement.budget m L
  have hB : Layout.budget m 1 ≤ B₀ := le_max_left ..
  obtain ⟨d,h₁⟩ := h.ready hstrip hwide B₀ 1 k M (2*Z)
  have ht := Whitney.Read.depth_top hw hD
  filter_upwards [hd,he',hr.graphs B,hr.interior D,hw.large,h₁,
    ht.eventually_ge_atTop d,ht.eventually (record hβ hi (le_max_right g 16))]
    with s hs hv hg hu hw' h₁ h₂ h₃ j t hsize x hx u hy p S h₀ Q hS c hc r hz O ho Y hY
  obtain ⟨hp,hq⟩ := h₁ t (hsize.trans hg) j (mem_Icc.mpr ⟨hs _ hsize,hu⟩) h₂ x hx u hy
  have hbox : S ⊆ box (Probe.size B₀ j) := Density.Replacement.domain m L j
  obtain ⟨E,hE,hQ⟩ := hq h₀ S hbox
  have hfit := hv t hsize u hy hp.1
  have hsmall (i : Index p) : Expense.Record K (max g 16) j [reduced σ (window w s) (p.get i)] :=
    h₃ _ (hp.1.position i).center_le (hfit i)
  exact recover hS mark x hσ (zero_le_one.trans hw') hz h₀ (hco s _) (he s _) hp
    hQ hB hbox hE Y hY (place hp.1 L hL) hsmall hc O ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
