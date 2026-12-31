module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Gradient.Result

/-! A single finite step preserves the existence of a trial estimate, allowing its constants to change. This argument precedes all uniform bounds on the orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Finset Filter MeasureTheory Reference Carrier
open Meet.Reading (Hilbert project positive)
open Meet.Restart
open Meet.Restart.Layer (translate difference difference_bound)
open Meet.Taylor (table loss loss_nonneg)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ d D c C B ε : ℝ} {n R k : ℕ}

open Trial (Whole Linked Settings Transfer)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {U V : Type} [Nonempty U] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    [Nonempty V] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {u : Letters U} {v : Letters V} {F : ∀ r, Word U r → ℝ} {G : ∀ r, Word V r → ℝ}
    {a : Settings} {m M₀ M C₀ C₁ L₀ L₁ k₀ : ℕ} {K₀ c₀ : ℝ}

def HasTrial (u : Letters U) (F : ∀ r, Word U r → ℝ) :=
  ∃ M ≥ (1:ℕ), ∃ H L : ℕ, ∃ K ≥ (0:ℝ), ∃ k : ℕ, ∃ c > (0:ℝ), Whole u F M H L K k c

omit [MeasurableSingletonClass U] [MeasurableSingletonClass V] in
private theorem advance_trial (h : Transfer u F v G (width m) M₀ M C₁ L₁ C c)
    (hM : 1 ≤ M) (hC : 0 ≤ C) (hc : 0 < c) (hK : 0 ≤ K₀) (hc₀ : 0 < c₀)
    (ht : Whole u F M₀ C₀ L₀ K₀ k₀ c₀) : HasTrial v G := by
  let k := max 9 k₀
  have hk : 9 ≤ k := le_max_left ..
  have hk₀ : k₀ ≤ k := le_max_right ..
  by_cases hm : m = 0
  · subst m
    let d := min (c₀/5) c
    have hd : 0 < d := lt_min (by positivity) hc
    have hd' : 5*d ≤ c₀ := by linarith only [show d ≤ c₀/5 from min_le_left _ _]
    have hh : Transfer u F v G 1 M₀ M C₁ L₁ C c := h
    exact ⟨M,hM,max C₀ C₁,max 16 (max (5*L₀) L₁),2*K₀*(2:ℝ)^k+C,by positivity,k,d,hd,
      hh.first ht hK hC hk hk₀ hd (min_le_right ..) hd' le_rfl
        (le_max_left ..) (le_max_right ..) (by omega) (by omega) (by omega)⟩
  let d := min c₀ c
  have hb : 3 ≤ width m := by unfold width; omega
  refine ⟨M,hM,max C₀ C₁,max L₀ L₁,2*K₀*((2*width m:ℕ):ℝ)^k+C,by positivity,
    k,d,lt_min hc₀ hc,?_⟩
  intro L hL R hR
  have hr : Trial.Radius (width m) L L := .inr ⟨hb,le_rfl,by omega⟩
  have he := ht L (by omega) _ (hr.fits ((Nat.mul_le_mul_right _ (le_max_left ..)).trans hR))
  apply Trial.Strong.mono (h L L R (by omega) hr
    ((Nat.mul_le_mul_right _ (le_max_right ..)).trans hR) _ he)
  exact Trial.combine_bound hK hC hk (min_le_right ..)
    ((Trial.factor_mono hk₀ (min_le_left ..)).trans
      (Trial.factor_space (by omega : 1 ≤ 2*width m))) le_rfl

theorem propagate (h : Linked a m u F v G) (hu : Homogeneous u) (hv : Homogeneous v)
    (hp : ∀ S x, 0 < entries v S x) (hK : 0 ≤ K₀) (hc₀ : 0 < c₀)
    (ht : Whole u F M₀ C₀ L₀ K₀ k₀ c₀) : HasTrial v G := by
  obtain ⟨M,hM,hf⟩ := a.transfer m
  obtain ⟨_,_,_,hC,_,hc,hs⟩ := hf (max M M₀) (le_max_left ..)
  exact advance_trial (hs (le_max_right ..) hu hv hp h) (by omega) hC hc hK hc₀ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
