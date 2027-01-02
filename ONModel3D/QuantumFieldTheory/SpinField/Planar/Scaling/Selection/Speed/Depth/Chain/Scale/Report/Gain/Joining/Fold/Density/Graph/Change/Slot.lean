module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Change.Gate
import Mathlib.Tactic.Positivity

/-! Pass the two probe bounds to every actual slot, including the words checked by its own wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change

open Filter Finset Real WordJet PowerSeries
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open Cut.Wall (feeAt fee_ge_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k : ℕ} {H K M ε δ c A E ρ a B W : ℝ}
    {r : Realization b t} {f g h : Words t → Direction}

theorem slot_bound (hw : (b.scheme (form t)).Bounded L H) (hK : 1 ≤ K)
    (hM : 1 ≤ M) (he : 0 ≤ E) (hd : 0 ≤ δ)
    (hc : 0 ≤ c) (hfee : c * feeAt κ L H K ≤ 1)
    (hi : Initial b t ε j r f K c) (hi' : Initial b t ε j r g K c)
    (hf : Controlled t ε j k f K M) (hg : Controlled t ε j k g K M)
    (hfg : Controlled t ε j k (f-g) K δ) (hh : Controlled t ε j k h K E)
    (z : Contact.Slot t) (hz : Suitable ε b.base b.inner b.outer t j z) :
    Rated (testNorm k (M * feeAt κ L H K)⁻¹) ((cap κ L H K)^Cut.length z) E δ
      (fill b t f z) (fill b t g z) (slots b t f h z) (slots b t g h z) := by
  rcases z with w | ⟨i,l,x,y⟩
  · let a := M * feeAt κ L H K
    let B := cap κ L H K
    have h₀ := zero_le_one.trans hK
    have hm : M ≤ a := le_mul_of_one_le_right (zero_le_one.trans hM) (fee_ge_one L H hK)
    have ha := hM.trans hm
    have hb : 2*K ≤ B := (le_max_left ..).trans (le_max_left ..)
    have hx : 2*K^(w.card+1) ≤ B^(w.card+1) := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ 2*K) hb _)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _))
        (pow_nonneg h₀ _)
    have hk := pow_le_pow_left₀ h₀ ((le_mul_of_one_le_left h₀ (by norm_num : (1:ℝ) ≤ 2)).trans hb)
      (w.card+1)
    have hu {p : Words t → Direction} (hp : Initial b t ε j r p K c)
        (h₁ : Controlled t ε j k p K M) :
        testNorm k a⁻¹ (p w) ≤ B^(w.card+1) :=
      (Cut.Program.shrink ha (hp.source w hz) ((h₁ w hz).trans
        (mul_le_mul_of_nonneg_right hm (pow_nonneg h₀ _)))).trans hx
    have hv : testNorm k a⁻¹ (h w) ≤ E*B^(w.card+1) :=
      (Cut.Program.contract _ ha).trans ((hh w hz).trans (mul_le_mul_of_nonneg_left hk he))
    refine ⟨⟨hu hi hf,hu hi' hg,?_⟩,⟨hv,hv,?_⟩⟩
    · exact (Cut.Program.contract _ ha).trans ((hfg w hz).trans (mul_le_mul_of_nonneg_left hk hd))
    change testNorm k a⁻¹ (h w - h w) ≤ δ * (E * B^(w.card+1))
    rw [sub_self,map_zero]
    exact mul_nonneg hd ((apply_nonneg ..).trans hv)
  obtain ⟨hl,hv⟩ := hz
  have h₁ := (hi.stable hw hK hc hfee hl hv).1
  have h₂ := (hi'.stable hw hK hc hfee hl hv).1
  rw [Cut.length,pow_one]
  exact gate_bound (hw i l hl) hK hM he hd h₁ h₂
    (fun i j z => hf _ (hv i j z)) (fun i j z => hg _ (hv i j z))
    (fun i j z => hfg _ (hv i j z)) (fun i j z => hh _ (hv i j z)) x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change
end
