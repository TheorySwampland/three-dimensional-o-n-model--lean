module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Enclose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Propagate

/-! Choose the enclosing radius by rounding up at a fixed multiple of
the diameter. Apply the sector transfer only after the finite-order
merger at this radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest Prediction Finset MeasureTheory Stress.Fixed NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R m k b k₀ : ℕ} {a W H U c C L η : ℝ}

theorem rise (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (ha : 0 ≤ a) (hc : 0 < c) (hH : 0 ≤ H) (hU : 0 ≤ U) (hL : 0 ≤ L)
    (hcost : ∀ l ≥ k, Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) c)
    (hw : Control ν a W) (hC : 0 < C) (hf : Flow ν k₀ C) (h₀ : k₀ ≤ k)
    (hm : 0 < m) (hk : 0 < k) (hb : 64*k ≤ b)
    (hη : 0 < η) (hη' : η ≤ 1) (ht : ((b:ℝ)+2)^(2*m) * η < 1)
    (hl : Sharp ν T M R m k a H) (hu : Point ν T M R (m+1) U) (hlo : Low ν T M R m a L) :
    Full ν T M R (m+1) (b+1) a (loss c C * outerCost m k b η a W c H U L) := by
  intro I _ _ _ hi x q _ flag j z l _ hd
  obtain ⟨D,hD⟩ := Induction.diameter x
  let n := ⌈(b : ℝ)*D⌉₊
  have hn : Band k b η D n := by
    refine ⟨hk,by exact_mod_cast hb,hη,hη',?_,Nat.le_ceil _,?_⟩
    · exact (gap_one (x z) (x z)).trans (hD.1 z z)
    · have hh : 1 ≤ D := (gap_one (x z) (x z)).trans (hD.1 z z)
      have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ (b : ℝ)*D)
      unfold n
      linarith only [he,hh]
  have hnl : n ≤ l := by
    obtain ⟨i,u,he⟩ := hD.2
    apply Nat.ceil_le.mpr
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ b)) hD.pos.le).trans ?_
    rw [← he]
    exact hd i u
  obtain ⟨t,ht',hp⟩ := enclose hν hR ha hc hH hU hL hcost hw hn ht hl hu hlo hD hm hi
    q flag j z
  have hs (i) (_ : i ∈ (univ : Finset I)) : gap (x i) (x z) ≤ ↑(n/2 : ℕ) :=
    (hD.1 i z).trans hn.half
  have hG := outerCost_nonneg m k b η a W H U hc hL
  have hp' := hf.propagate (F := body ν T M R (m+1) x q flag j univ z)
    (j := legs q flag univ) hν hC hc
    (mul_nonneg hG (show 0 ≤ t.product R a x univ from (Real.exp_pos _).le))
    (hcost _ hn.long) hR (hk.trans_le hn.long) (h₀.trans hn.long) hnl
    (body_bounded ..) (body_depends hs)
    (body_mode hν univ_nonempty (by rw [card_univ,hi]) hs) hp
  rw [← mul_assoc] at hp'
  exact ⟨t,ht',hp'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
