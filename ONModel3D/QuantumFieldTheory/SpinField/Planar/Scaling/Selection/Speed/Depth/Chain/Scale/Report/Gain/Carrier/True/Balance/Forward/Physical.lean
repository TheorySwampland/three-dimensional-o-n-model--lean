module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Uniform
import Mathlib.Tactic.Positivity

/-! The physical one-step expansion with arbitrary prescribed order, final moment and lower bound on the logarithmic panel coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference NonGaussian
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (grouped)
open Meet.Reading (positive)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Real (log)
open scoped Classical

set_option maxHeartbeats 800000 in
theorem physical_forward {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ForwardExpansion ν δ₀ := by
  obtain ⟨δ₁,hδ₁,h₁⟩ := slim_raw hν
  obtain ⟨δ₂,hδ₂,h₂⟩ := carry_one hν
  obtain ⟨δ₃,hδ₃,c,hc₀,C,hC,h₃⟩ := display hν
  obtain ⟨δ₄,hδ₄,c',hc',C',_,h₄⟩ := physical_stages hν
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄),lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),?_⟩
  intro A _ _ _ _ m K hc r hr β hK κ hκ _ t₀ k ht hk
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t₀ ≠ 0 by omega)
  obtain ⟨U,_,_,_,_,J,b₀,G,tr⟩ := tracked r
  obtain ⟨L,hL,hcap⟩ := tr.size κ hκ
  let j := 2*(2*k)+Fibre.order (t+1) (2*k)
  let B := 24*(t+2)+61+r.length
  let I := (jetReserve B t+1)*j
  have hj : Fibre.order (t+1) (2*k) ≤ j := Nat.le_add_left _ _
  have hj' : 2*(2*k) ≤ j := Nat.le_add_right _ _
  have hi : j ≤ I := Nat.le_mul_of_pos_left j (Nat.succ_pos _)
  refine ⟨I,(t+2)*j,by omega,(show 0 < (t+2)*j from Nat.mul_pos (by omega) (by omega)),?_⟩
  intro d hd D hD e he b hb u a C₀ h₀
  obtain ⟨W,hW,T,_,hraw⟩ := h₁ k (by omega) m d hd D hD
  obtain ⟨τ,hτ,M,_,hcarry⟩ := h₂ k (by omega) m b hb
  obtain ⟨R,hR⟩ := jetRadius_exists B t j I (2^(t+1)*(2*k)) u hd (lt_min he hW)
    hb (lt_min hc₀ hc')
  obtain ⟨F,hF,σ,hσ,hσ',η,hη,hu⟩ :=
    hR.forward_uniform (len := r.length) le_rfl hk hj hj' le_rfl hd he hb hc₀ hc' hW hL.le
      D C C' T M κ m a (Fintype.card (Word A m × U)) h₀
  refine ⟨F,hF,min (σ/2) τ,lt_min (by positivity) hτ,u+1,η,hη,?_⟩
  intro μ p p' q q' f f' g g' H hp hq l₀ P O δ hδ hP hO heq hv y hy hy' hdis hinv hH hZ
  obtain ⟨hδ',hδ''⟩ := le_min_iff.mp hδ
  obtain ⟨h₁',h₂'⟩ := le_min_iff.mp hδ'
  obtain ⟨h₃',h₄'⟩ := le_min_iff.mp hδ''
  obtain ⟨Q,s,n,l,h⟩ := hu y hy hy'
  let N := ⌈F*(1-log y)⌉₊
  have hread : Reads (Tier.duo (grouped P m) J) O (b₀ ∘ Prod.snd) := by
    rw [heq,← hr]
    exact reads_last tr.channel _
  have ho := h₃ hP hO J b₀ hq.base.homogeneous h₃' hread
  have hstage : StageBand Q (Tier.duo (grouped P m) J) δ (tape (blockTable q hP.entries_pos m N) J) (2*k) (t+1) s :=
    h₄ (A := A) (U := U) (m := m) (N := N) (P := Q) (s := s) (k := 2*k) (d := t+1) hP J h₄' h.stages
  have hV := hraw hc (by omega : 2*k ≤ I) h₁' hP hO heq hp.base hp.top hq.base hq.top hκ hq.push
  have htr := hcarry hc h₂' hP hO heq hq.base.homogeneous hq.top.homogeneous
    (positive hq.base.lower hκ) hq.push _ (hZ.mono (by omega) le_rfl le_rfl)
  have hstep := h.scene.step hκ hk hD.le he hb hK hp hq tr hr
    (fun i hi x V S =>
      (hcap hp.base.lower (positive hp.base.lower hκ) N i (hi.trans (Nat.le_succ _)) x V S).trans h.cap)
    hdis hinv hH hZ hv hstage ho hc₀ hC.le h.observed hσ hσ' hτ hW h.raw h.shift hV htr
  exact hstep.mono le_rfl h.price h.accuracy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
