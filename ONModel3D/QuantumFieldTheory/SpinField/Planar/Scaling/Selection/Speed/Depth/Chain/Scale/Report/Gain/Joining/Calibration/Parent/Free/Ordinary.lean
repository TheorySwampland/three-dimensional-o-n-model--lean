module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.ActionStep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Cell

/-! A stationary ordinary letter has the exact exterior reading of the entire free row under the original unedited rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free

open Finset Network Network.Flow
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Slot (Mass Room point)
open Letter.Period.Magnetic
open Report (Step Active Mode vacuum zone)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Symmetry.Cube (probe)
open Meet.Terminal (rule)
open Gap.Physical (Block)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u Δ σ γ t : ℝ} {m : ℕ} {η : Wide}
    (S : Step F u Δ σ m A Θ) (b : Block F m u t)
    (Y : A → Mass F u) (pad : A)
    {K : Reference.Channel (width m) A} (hc : Meet.Mixing.Interior K)
    {ρ : Group3 →* Equiv.Perm A}

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

open Letter.Period.Magnetic.Recovery

theorem ordinary (ht : S.r ≤ t) (h : Room F u S.η γ) (o : F.Tables)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o S.η.width))
    (hk : S.weights.Realizes K S.mark S.r) (hY : ∑ a, Y a = vacuum F u S.η)
    {O : Family} (hO : Symmetry.Cube.Cover F u O) (a : A) :
    ∑ w, Gap.Array.extend (zone m t) pad
      (Gap.Array.row (b.test S.η h.fit.one (probe h o O)) (fun _ => Y)) w * (rule hc 0 w).mass a =
      probe h o O (Full.update S K Y a) := by
  let D := Gap.Array.extend (zone m t) pad
    (Gap.Array.row (b.test S.η h.fit.one (probe h o O)) (fun _ => Y))
  have hL : Initial.Tested (probe h o O) := ⟨_,fun _ => rfl⟩
  have he (s : Active m S.r) (j : Fin s.val.card → Mode A) :
      ∑ w, D w * Gap.symbol S.mark s.val j w =
      probe h o O (Full.productMap S (Full.bundle S Y s j)) :=
    (symbol_sum S b Y pad s ht (hA := h.fit.one) hL
      (Symmetry.Cube.permutes h o hO hi) hY j).trans
      (Symmetry.Cube.dense S hY hi s j O hO).symm
  change ∑ w, D w * (rule hc 0 w).mass a = _
  rw [Full.expansion S K Y a hk]
  simp only [Gap.expand hc hk,mul_sum,map_sum,map_smul,smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← he s j,mul_sum]
  exact sum_congr rfl fun w _ => mul_left_comm _ _ _

theorem equilibrium (hη : S.η = η) (ht : S.r ≤ t) (h : Room F u η γ) (o : F.Tables)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hp : Symmetry.Cube.Preserves F (Flow.value F.cost F.period_pos o η.width))
    (hk : S.weights.Realizes K S.mark S.r) (hb : Carrier.Tier.Respects ρ K)
    (hclear : 1 < S.clearance) {x : Table.Map F.Tone}
    (hY : Full.Step.normalized ρ η Y) (hr : Gap.Release.Colors h o S x Y)
    (hx : S.action (Initial.Orbit.project ρ) x Y = Y)
    {O : Family} (hO : Symmetry.Cube.Cover F u O) (a : A) :
    ∑ w, Gap.Array.extend (zone m t) pad
      (Gap.Array.row (b.test η h.fit.one (probe h o O)) (fun _ => Y)) w * (rule hc 0 w).mass a =
      probe h o O (Y a) := by
  subst η
  have he := Symmetry.Cube.action_step S hi hp hk hb hclear hY hr a
  rw [hx] at he
  exact (ordinary S b Y pad hc ht h o hi hk hY.1 hO a).trans (he O hO).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free
end
