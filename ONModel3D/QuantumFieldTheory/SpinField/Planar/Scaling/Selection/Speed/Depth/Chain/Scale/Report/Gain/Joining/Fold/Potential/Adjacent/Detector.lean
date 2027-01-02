module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Nearby
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Axis.Row
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reset at the measured forward row itself, paying its uniformly small detector mismatch before the first comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

open Actual.Overlap
open Actual.Update.Power (Form extract)
open Actual.Overlap.Neighbor (signal firstRow reset)

variable {n : ℕ} {x : ℕ → X} {ξ : X}

open Actual.Ancestor
open Actual.Ancestor.Coordinate (curve)
open Actual.Overlap (Pushed)
set_option maxHeartbeats 2200000 in
theorem signal_price (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ s in l,
      ‖Neighbor.signal D p.W.sites p.geometry.floor p.F p.R j x y n s‖ ≤ C*y s^16 := by
  have hv (i : ℕ) := (p.series.stage i).tame p.series.built
  obtain ⟨k,a,_,h⟩ := Polynomial.leading_tame (N := n) («U» := Jet.input hκ p.lower p.Y p.F)
    (fun i _ => hv i)
  obtain ⟨d,_,h⟩ := h 2 le_rfl
  obtain ⟨C,hC,h⟩ := h 1 one_pos
  refine ⟨C*(1+(p.W.N:ℝ))^a*Sensor.weight D p.W.sites,?_⟩
  filter_upwards [hj.eventually h,hy.pos,hy.zero.eventually_le_const one_pos,hx,
    (p.geometry.hr.comp hj).eventually (eventually_gt_atTop 0)] with s hp hy hu hx hr
  have hpair : ‖(x s,y s^16)‖ ≤ 1 :=
    max_le hx (by rw [Real.norm_of_nonneg (pow_pos hy 16).le]; exact pow_le_one₀ hy.le hu)
  have hb := hp _ hpair (p.R (j s)) (by change 0 < p.R (j s) at hr; omega)
  rw [sub_self,Meet.Green.discount] at hb
  simp only [Int.natAbs_zero,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] at hb
  have ht := (hb.scale (y s^16)).row
  rw [abs_of_pos (pow_pos hy _),← Polynomial.curve_eq] at ht
  have hrow : Reverse.Cost (p.q (j s) (p.R (j s)+1)) k a (y s^16*C)
      (firstRow p.F p.R j x y n s) := by
    simpa only [Jet.curve,Prod.snd_sum,Prod.smul_snd,Jet.input,Jet.point,Jet.following,
      firstRow,Polynomial.row] using ht
  exact (Reverse.center_bound D p.W.sites (p.geometry.floor (j s)) (by positivity) hrow).trans_eq
    (by ring)


variable [FiniteDimensional ℝ X]

def reparam (s : ℕ) := (measured_rows (Jet.row p.R p.F) s).forward (D.pull v.K)

def scan (j : ℕ → ℕ) (x : ℕ → X) (y : ℕ → ℝ) (n s : ℕ) :=
  Coordinate.curve n (reparam p (j s)) (x s) (y s^16)

theorem near_detector (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hP : Pushed l y j v.interior p.R p.F) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (n k : ℕ) :
    ∀ᶠ s in l, ‖Neighbor.signal D p.W.sites p.geometry.floor p.F p.R j x y n s -
      scan p j x y n s‖ ≤ y s^k := by
  have hD := Coordinate.Forward.detect hy p.W.sites hP
  have h₁ := eventually_all.mpr fun i : Fin n => hD (i.val+1) (k+1)
  have h₂ := Overlap.axis_polynomial p.series
    (p.geometry.hr.eventually (eventually_ge_atTop 1)) n
  filter_upwards [h₁,hj.eventually h₂,hx,hy.pos,hy.zero.eventually_le_const one_pos,
    Residual.absorb_nat hy (Nat.lt_succ_self k) n] with s h₁ h₂ hx hp hl he
  rw [Neighbor.signal,firstRow,Polynomial.Series.identify p.series,h₂,scan,norm_sub_rev,
    Coordinate.curve,Coordinate.curve,← sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans (sum_le_card_nsmul _ _ (y s^(k+1)) ?_) ?_)
  · intro i _
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (by positivity) (pow_le_one₀ hp.le hl))).trans (h₁ i (x s) hx)
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using he

theorem scan_price (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hP : Pushed l y j v.interior p.R p.F) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ s in l, ‖scan p j x y n s‖ ≤ C*y s^16 := by
  obtain ⟨C,hC⟩ := signal_price p hj hy hx n
  refine ⟨C+1,?_⟩
  filter_upwards [hC,near_detector p hj hy hP hx n 16] with s ha hb
  rw [add_mul,one_mul]
  rw [norm_sub_rev] at hb
  refine le_trans ?_ (add_le_add ha hb)
  rw [add_comm,← sub_le_iff_le_add]
  exact norm_sub_norm_le ..

theorem scan_unit (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hP : Pushed l y j v.interior p.R p.F) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (n : ℕ) :
    ∀ᶠ s in l, ‖reset y (scan p j x y n) s‖ ≤ 1 := by
  obtain ⟨C,hC⟩ := scan_price p hj hy hP hx n
  exact Neighbor.reset_small hy ((hC.and (Residual.absorb_nat hy (by decide : 8 < 16) C)).mono
    fun _ h => h.1.trans h.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
