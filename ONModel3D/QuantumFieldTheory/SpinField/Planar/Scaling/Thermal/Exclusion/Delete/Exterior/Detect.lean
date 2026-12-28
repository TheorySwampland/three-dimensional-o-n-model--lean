module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Induced

/-! Mixing decay for sources on the three nested physical limits.
All refinements use the same charge, radial gap and first-radius
constant even though the inserted test can change at every index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample)
open Detection.Positive.Axial (shifted)
open Detection.Positive.Cross (Frame)
open Detection.Mixing (borel Priced Tested Projection)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {ι : Type*} {u : Ultrafilter ι} {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {K : Family N Detection.Positive.Axial.width}
    {d b B y s : ℝ} {ξ : ℝ → P.E} {T : ℝ → P.E →L[ℝ] P.E}
open Detection.Mixing (spin Action PositivePlane Order SimpleBottom Observed averaged)
open Detection.Positive.Cross (wave inner_move)

variable {C : Frame P l} {χ : P.Charge} {v : P.E} {Q : ℝ × ℕ × ι → Wall.Pair}
    {U : P.E →L[ℝ] P.E}
open Detection.Mixing (Transport Doubling RegularHeat pull Advances Local distance factor factor_pos)
variable {J : ℕ} {ψ : P.Charge} {p r : ι → ℕ}

theorem SourceField.observed {w : Ultrafilter (ℝ × ℕ × ι)}
    (h : SourceField C ξ N Q) (hw : (w : Filter (ℝ × ℕ × ι)) ≤ limits l atTop)
    (hs : 0 < s) (hr : Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 s)) :
    Observed (pull C (leaf.mono_left hw)) (fun z => (Q z).X) (fun z => r z.2.2) (ξ s) := by
  let D := pull C (leaf.mono_left hw)
  have hv := (h s hs r hr).mono_left hw
  refine ⟨(D.norm _).congr_dist ?_,?_⟩
  · refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hv
    rw [dist_comm,Real.dist_eq,dist_eq_norm]
    exact abs_norm_sub_norm_le ..
  rw [← real_inner_self_eq_norm_sq]
  exact inner_move (D.product (ξ s) (ξ s)) hv (D.norm _)

variable [CompleteSpace P.E] {S : Motion P}

theorem System.detect [l.NeBot] (h : System C S N J B)
    (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hh : RegularHeat P) (hc : S.Charge χ ψ) (hd : 0 ≤ P.bottom χ)
    (ho : Order P χ) (hs : SimpleBottom P χ)
    (hf : S.Forward (P.bottom χ) (P.ground χ))
    (hk : SourceField C (S.orbit (P.bottom χ) (P.ground χ)) N Q)
    {A : ℝ} (ha : SourceBounds (limits l atTop) (fun z => N z.2.2) Q (P.bottom χ) A) :
    ∃ α D : ℝ, P.bottom χ < α ∧ α ≤ P.bottom χ + 1 ∧ 0 < D ∧
      Detection.Decay (limits l atTop) (fun z => N z.2.2) Q α (P.bottom χ) D := by
  refine Detection.Mixing.transport_decay (B := B) (J := J) ht (hn.comp leaf) ha hd
    ho hs hh h.price.le ?_
  intro w hw q s hs' hq
  let r (i : ι) := 2*q (N i)
  have h₁ : Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 (2*s)) := by
    simpa only [r,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,Function.comp_apply] using
      (hq.comp hn).const_mul (2:ℝ)
  have h₂ : ∀ᶠ i in l, 2 ≤ r i := by
    filter_upwards [hn.eventually (hq.eventually (Ioi_mem_nhds hs'))] with i hi
    change 0 < (q (N i) : ℝ)/N i at hi
    have hx : 0 < q (N i) := Nat.pos_of_ne_zero (fun he => by simp [he] at hi)
    exact Nat.mul_le_mul_left 2 hx
  have hs₂ := mul_pos (by norm_num : (0:ℝ)<2) hs'
  have h₃ := mul_pos (factor_pos J) hs₂
  have hu := leaf.mono_left hw
  refine ⟨h.transport hn hc hs₂ h₁ hu, (factor J*(2*s))^(-P.bottom χ),
    h.first ht hn hh hc hs₂ h₁ h₂ hu,(Real.rpow_pos_of_pos h₃ _).ne',?_⟩
  simp only [transport,pow_zero,one_mul,hf.primary h₃]
  exact hk.observed hw h₃ (plate_limit h₁ J)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
