module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Balance

/-! Normalize only the primitives. The common input law and the background are unchanged when the primitive budget varies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical


open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Taylor (table)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Actual.Update.Ring
open Real (exp)
local notation "Ω" => SpinConfiguration 2


namespace Gauge
set_option maxHeartbeats 1100000

open Actual.Update
open Actual.Ancestor.Marginal.Trim (stem stem_cut bud_read)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Layer.Band.Tree (grouped)
local notation "τ" => StatisticalMechanics.move
variable {A U : Type} {m N s d k : ℕ} {u : Site} {P : Precision}
    {δ D c C ρ : ℝ} {ν : ProbabilityMeasure Ω}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) {H V : Layers A}


theorem deliver (hh : Homogeneous z) (hk : 1 ≤ k) (hc : 0 < c)
    (B : ↥(box 1) → ↥(box m) → Layers A) (h : ∀ v i, Decays z (2*k) c C (B v i))
    (a : ℝ) {r : ℝ} (hr : 0 < r) :
    Couple.Shifts hh k c (((box 1).card*((box m).card*C))*r)
      (a • (Hilbert.tests z).one + r • ∑ v, gradient hh v (fun i => summed z (B v i))) := by
  have H := shift_sum hh hk hc (fun v i => r • B v i) (fun v i => (h v i).scale r) a
  have he (v : ↥(box 1)) :
      gradient hh v (fun i => summed z (r • B v i)) =
        r • gradient hh v (fun i => summed z (B v i)) := by
    simp only [gradient,summed_scale,map_smul,smul_sum,smul_sub]
  simp only [he,← smul_sum,abs_of_pos hr] at H
  exact H.mono (by omega) le_rfl (by exact le_of_eq (by ring))

end Gauge

theorem gauge {ν : ProbabilityMeasure Ω} {η : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hη : η ≤ (display hν).choose) :
    Gauge ν η := by
  intro m d k hk
  have hk' : 0 < 2*k := by omega
  refine ⟨input d (2*k),(input_two d hk').trans (input_le d _),?_⟩
  intro δ hd D hD b hb
  have he := lt_min hd hb
  have hL : 0 < max D 1 := lt_max_of_lt_left hD
  obtain ⟨c,hc,C,hC,hp⟩ := Gauge.price hν m d (2*k) hk' he hL
  have hcard (n : ℕ) : 0 < ((box n).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,Critical.mem_box_norm.mpr (by simp)⟩)
  refine ⟨c,hc,(box 1).card*((box m).card*C),mul_pos (hcard _) (mul_pos (hcard _) hC),?_⟩
  intro A _ _ _ _ q z K hi hq hz hh H V hs hf hv r hr hsh
  have hs' : Step ν hi q z (display hν).choose := by
    refine ⟨hs.homogeneous,hs.push,?_⟩
    obtain ⟨l,P,O,κ,ε,hε,ha⟩ := hs.reported
    exact ⟨l,P,O,κ,ε,hε.trans hη,ha⟩
  obtain ⟨a,G,hG,ha⟩ := hsh
  let T := fun v => r⁻¹ • G v
  have hT (v) : Decays q (input d (2*k)) (min δ b) (max D 1) (T v) := by
    refine ((hG v).scale r⁻¹).mono le_rfl (min_le_right ..) ?_
    rw [abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
    exact le_max_right _ _
  have h₁ := hf.mono le_rfl (min_le_left δ b) (le_max_left D 1)
  have h₂ := hv.mono le_rfl (min_le_left δ b) (le_max_left D 1)
  have heq : summed q V = a • (Hilbert.tests q).one +
      r • ∑ v : ↥(box 1), (translate hs'.homogeneous v.val (summed q (T v)) - summed q (T v)) := by
    rw [ha]
    simp only [T,summed_scale,map_smul,← smul_sub,← smul_sum,smul_inv_smul₀ hr.ne']
  rw [Gauge.balance hi hq hz hν hs' hh (by omega) he hL h₁ h₂ hc
    (fun ht => hp hi hq hz hs' h₁ ht) hT heq]
  exact Gauge.deliver hh (by omega) hc _ (fun v => hp hi hq hz hs' h₁ (hT v)) _ hr


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
