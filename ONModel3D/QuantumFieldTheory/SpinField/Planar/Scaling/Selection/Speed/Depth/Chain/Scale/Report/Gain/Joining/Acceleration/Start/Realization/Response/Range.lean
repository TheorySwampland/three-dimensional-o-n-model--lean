module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Ball

/-! At fixed support, a positive lower bound on the insertion radius and a bounded center control the full diagram gap, even for an empty original word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt Proper)
open Filter MeasureTheory Finset
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Transfer.RealArc (column matrix sampled shrink)
open QFTInfra.Foundation (Point)
open Start.Contact (raw)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η : Wide}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {d : ℕ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QFTInfra.Foundation (Point)
open QFTInfra.Foundation (radius)
open Network.Flow.Room (count_pad)
open Network.Volume (unitVolume)
open Real (exp)
variable {L H : ℝ}

theorem pad_bound (F : Frame κ) (w : Flow.Family) (hL : 0 < L) (H : ℝ) :
    ∃ l R : ℝ, 0 < l ∧ l ≤ R ∧ ∀ q : Flow.Sphere, QFTInfra.Foundation.radius q.1 ≤ H → L ≤ q.2.val →
      q.2.val ≤ H → ∀ i : Fin (pad w q).1,
        l ≤ ((pad w q).2 i).first ∧ ((pad w q).2 i).last F.ratio.val ≤ R ∧
          QFTInfra.Foundation.radius ((pad w q).2 i).center ≤ R := by
  have h : ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ i, l ≤ (w.2 i).first :=
    eventually_all.mpr fun i => ((eventually_lt_nhds (w.2 i).first_pos).filter_mono nhdsWithin_le_nhds).mono
      fun _ hi => hi.le
  have h₁ : ∀ᶠ l in 𝓝[>] (0:ℝ), 0 < l ∧ l < L := Ioo_mem_nhdsGT hL
  obtain ⟨l,⟨hl,hL'⟩,hw⟩ := (h₁.and h).exists
  have hu : ∀ᶠ R in atTop, ∀ i, (w.2 i).last F.ratio.val ≤ R ∧ QFTInfra.Foundation.radius (w.2 i).center ≤ R :=
    eventually_all.mpr fun i => (eventually_ge_atTop _).and (eventually_ge_atTop _)
  obtain ⟨R,hR,h₁,h₂⟩ := ((eventually_ge_atTop l).and ((eventually_ge_atTop H).and hu)).exists
  refine ⟨l,R,hl,hR,fun q hq ha hb i => ?_⟩
  change Fin (w.1+1) at i
  cases i using Fin.addCases with
  | left i =>
    simp only [pad,Flow.join,Fin.append_left]
    exact ⟨hw i,h₂ i⟩
  | right i =>
    simp only [pad,Flow.join,Fin.append_right]
    exact ⟨hL'.le.trans ha,hb.trans h₁,hq.trans h₁⟩

theorem expense_bound (F : Frame κ) {ι : Type} [Fintype ι] (x : ι → Item)
    (hl : 0 < L) (hL : L ≤ H)
    (hx : ∀ i, L ≤ (x i).first ∧ (x i).last F.ratio.val ≤ H ∧ QFTInfra.Foundation.radius (x i).center ≤ H) :
    expense F.ratio.val x ≤ 1 + Fintype.card ι + count x +
      gapRate F.ratio.val * (unitVolume * Real.log ((H+H)/H) +
        2 * (Fintype.card ι * (unitVolume * (Real.log ((L/H)⁻¹) + 3)))) := by
  have hH := hl.trans_le hL
  have hd : H ≤ H+H := le_add_of_nonneg_right hH.le
  have hs : breadth F.ratio.val x ≤ H+H := by
    refine breadth_le (hH.le.trans hd) (fun i => (hx i).2.1.trans hd) fun i j => ?_
    have hb := Mobius.radius_sub_le (x i).center 0 (x j).center
    rw [Mobius.radius_comm 0,sub_zero,sub_zero] at hb
    exact hb.trans (add_le_add (hx i).2.2 (hx j).2.2)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((omega_mono (fun i => (x i).first_pos) hs).trans ?_) (gapRate_pos _).le)
  refine omega_two _ _ 0 hH le_rfl hd (div_pos hl hH) ((div_le_one hH).mpr hL) fun i => Or.inl ?_
  rw [sub_zero,div_mul_cancel₀ _ hH.ne']
  exact ⟨(hx i).2.2,(hx i).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
